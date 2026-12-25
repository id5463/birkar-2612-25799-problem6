#!/usr/bin/env bash
set -euo pipefail

echo "==> Checking for sorry / admit / axiom / implemented_by / extern in code (comments stripped)"
python3 - <<'PY'
import pathlib, re, sys

def strip_lean_comments_and_strings(text: str) -> str:
    out = []
    i, n = 0, len(text)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            if text[i] == '\\' and i + 1 < n:
                i += 2
                continue
            if text[i] == '"':
                in_str = False
            elif text[i] == '\n':
                out.append('\n')
            i += 1
            continue
        if depth > 0:
            if text[i:i+2] == '/-':
                depth += 1
                i += 2
            elif text[i:i+2] == '-/':
                depth -= 1
                i += 2
            else:
                if text[i] == '\n':
                    out.append('\n')
                i += 1
            continue
        if text[i:i+2] == '--':
            while i < n and text[i] != '\n':
                i += 1
        elif text[i:i+2] == '/-':
            depth = 1
            i += 2
        elif text[i] == '"':
            in_str = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)

pat = re.compile(r'\b(sorry|admit|axiom|implemented_by|extern)\b')
bad = []
files = sorted(pathlib.Path('BirkarProblem6').rglob('*.lean')) + [pathlib.Path('BirkarProblem6.lean')]
for p in files:
    cleaned = strip_lean_comments_and_strings(p.read_text(encoding='utf-8'))
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        m = pat.search(line)
        if m:
            bad.append(f"{p}:{lineno}: forbidden token '{m.group(1)}' -> {line.strip()}")
if bad:
    print('\n'.join(bad))
    sys.exit(1)
print(f"OK: Scanned {len(files)} Lean files; zero sorry/admit/axiom/implemented_by/extern in code.")
PY

echo "==> Running #print axioms audit (Audit.lean)"
OUTPUT="$(lake env lean Audit.lean 2>&1)"
echo "$OUTPUT"
audit_out_file="$(mktemp)"
trap 'rm -f "$audit_out_file"' EXIT
printf '%s\n' "$OUTPUT" > "$audit_out_file"
python3 - "$audit_out_file" <<'PY'
import pathlib, re, sys

text = pathlib.Path(sys.argv[1]).read_text(encoding='utf-8')
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = []
count = 0

# Handle both single-line and multi-line Lean #print axioms output
for m in re.finditer(r"^'(.+)' depends on axioms: \[([^\]]*)\]", text, re.M):
    name = m.group(1)
    axioms = {tok.strip() for tok in m.group(2).split(",") if tok.strip()}
    extra = axioms - allowed
    count += 1
    if extra:
        bad.append(f"{name}: non-standard axioms {sorted(extra)}")

zero_count = len(re.findall(r"^'(.+)' does not depend on any axioms$", text, re.M))
total = count + zero_count

# Cross-check: total must equal the number of '#print axioms' directives in Audit.lean
# (comments stripped), so an unparsed line can never hide a declaration.
audit_src = pathlib.Path('Audit.lean').read_text(encoding='utf-8')
directives = 0
in_block = 0
for raw in audit_src.splitlines():
    s = raw.strip()
    if in_block:
        if '-/' in s:
            in_block = 0
        continue
    if s.startswith('--'):
        continue
    if s.startswith('/-'):
        in_block = 1
        continue
    if s.startswith('#print axioms'):
        directives += 1
if total != directives:
    bad.append(f"Audit.lean declares {directives} #print axioms directives but only {total} axiom lines were parsed (names containing an apostrophe are a known parser trap)")

if "sorryAx" in text:
    bad.append("Found sorryAx in Audit.lean output!")
if total == 0:
    bad.append("No audited theorem lines parsed from Audit.lean output!")

if bad:
    print("\n".join(bad))
    sys.exit(1)

print(f"OK: Audited {total} declarations ({zero_count} axiom-free, {count} using only subsets of {sorted(allowed)}).")
PY
