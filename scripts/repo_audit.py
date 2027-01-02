#!/usr/bin/env python3
"""Ground-truth repository structure & health audit for birkar-2612-25799-problem6.

Generates (with --write) or verifies (with --check) docs/FILE_MAP.md directly
from the actual Lean files, BirkarProblem6.lean, Props/*.lean, Audit.lean, and
docs/. Never reads or trusts prose claims from other .md files.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
from collections import Counter, defaultdict

ROOT = pathlib.Path(__file__).resolve().parent.parent
B6_DIR = ROOT / "BirkarProblem6"
ROOT_MOD = ROOT / "BirkarProblem6.lean"
AUDIT_FILE = ROOT / "Audit.lean"
PROPS_DIR = B6_DIR / "Props"
OUT_FILE = ROOT / "docs" / "FILE_MAP.md"

FORBIDDEN_RE = re.compile(r"\b(sorry|admit|axiom|implemented_by|extern|native_decide)\b")
IMPORT_RE = re.compile(r"^import\s+(BirkarProblem6(?:\.[A-Za-z0-9_]+)*)", re.M)
AXIOM_DIR_RE = re.compile(r"^#print axioms\s+(\S+)", re.M)
DOC_REF_RE = re.compile(r"\b(docs/[A-Za-z0-9_./-]+\.(?:md|json|txt))")


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i, n = 0, len(text)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if text[i] == '"':
                in_str = False
            elif text[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            depth = 1
            i += 2
        elif text[i] == '"':
            in_str = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def rel(p: pathlib.Path) -> str:
    return p.relative_to(ROOT).as_posix()


def mod_to_path(mod: str) -> pathlib.Path | None:
    p = ROOT.joinpath(*mod.split(".")).with_suffix(".lean")
    return p if p.exists() else None


def imports_of(p: pathlib.Path) -> list[str]:
    return IMPORT_RE.findall(p.read_text(encoding="utf-8"))


def bfs(starts: list[pathlib.Path]) -> set[pathlib.Path]:
    seen: set[pathlib.Path] = set()
    stack = [p for p in starts if p.exists()]
    while stack:
        cur = stack.pop()
        if cur in seen or not cur.exists():
            continue
        seen.add(cur)
        for mod in imports_of(cur):
            np = mod_to_path(mod)
            if np and np not in seen:
                stack.append(np)
    return seen


def group_key(p: pathlib.Path) -> str:
    parts = p.relative_to(B6_DIR).parts
    if len(parts) == 1:
        return "(top-level)"
    if parts[0] == "Vendor" and len(parts) > 2:
        return f"Vendor/{parts[1]}"
    if parts[0] == "Ports" and len(parts) > 2:
        return f"Ports/{parts[1]}"
    return parts[0]


def st_cluster(stem: str) -> str:
    if stem.startswith("Cy3") or stem.startswith("BlowupLog"):
        return "Cy3 / Lct / Delta3"
    if "Demarking" in stem or "Residual" in stem or "SchemeDemarking" in stem:
        return "Demarking"
    if any(k in stem for k in ("Flex", "Tangent", "LineContact", "PsiSeparable", "DivisionPoly", "Jet")):
        return "Flex / Jet (d=1 & rank)"
    if "ScalarDisc" in stem:
        return "ScalarDisc"
    if any(k in stem for k in ("Blr", "Bl1", "P1xP1", "DelPezzo")):
        return "BaseSurfaces (Bl1/P1xP1/dP)"
    if stem.startswith("Weierstrass"):
        return "Weierstrass (core/sheaf/moduli)"
    return "Other"


def collect() -> dict:
    b6_files = sorted(B6_DIR.rglob("*.lean"))
    props_files = sorted(PROPS_DIR.glob("*.lean")) if PROPS_DIR.exists() else []
    oai_dir = B6_DIR / "Vendor" / "OAI"
    oai_files = set(oai_dir.rglob("*.lean")) if oai_dir.exists() else set()

    # Group counts
    groups: dict[str, list[int]] = defaultdict(lambda: [0, 0])
    for p in b6_files:
        k = group_key(p)
        groups[k][0] += 1
        groups[k][1] += len(p.read_text(encoding="utf-8").splitlines())

    # Forbidden tokens across gate-scanned files (BirkarProblem6/**/*.lean + BirkarProblem6.lean)
    forbidden_hits: list[str] = []
    for p in b6_files + [ROOT_MOD]:
        cleaned = strip_lean_comments_and_strings(p.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            m = FORBIDDEN_RE.search(line)
            if m:
                forbidden_hits.append(f"{rel(p)}:{lineno}: {m.group(1)}")

    # Root imports & duplicates
    root_raw_imps = imports_of(ROOT_MOD)
    root_dup_imps = sorted(k for k, v in Counter(root_raw_imps).items() if v > 1)
    root_visited = bfs([ROOT_MOD])
    not_in_root = sorted(set(b6_files) - root_visited - set(props_files))
    not_in_root_non_oai = [p for p in not_in_root if p not in oai_files]

    # Props coverage
    props_visited = bfs(props_files)
    ungrouped = sorted(root_visited - props_visited - {ROOT_MOD})
    props_counts = {pf.stem: len(imports_of(pf)) for pf in props_files}

    # Vendor/OAI reachability from non-Props, non-OAI files
    non_oai_code = [p for p in b6_files if p not in oai_files and p not in props_files]
    oai_reachable = bfs(non_oai_code) & oai_files
    oai_direct = sorted(
        (rel(p), len([m for m in imports_of(p) if "Vendor.OAI" in m]))
        for p in non_oai_code
        if any("Vendor.OAI" in m for m in imports_of(p))
    )

    # Audit.lean
    audit_txt = AUDIT_FILE.read_text(encoding="utf-8")
    audit_decls = AXIOM_DIR_RE.findall(audit_txt)
    audit_dups = sorted(k for k, v in Counter(audit_decls).items() if v > 1)
    audit_apos = sorted(d for d in audit_decls if "'" in d)
    no_audit_mention = []
    for p in b6_files:
        if p.relative_to(B6_DIR).parts[0] in ("Vendor", "Props"):
            continue
        if p.stem not in audit_txt:
            no_audit_mention.append(rel(p))

    # StringTheory clusters
    st_clusters: dict[str, list[str]] = defaultdict(list)
    for p in sorted((B6_DIR / "StringTheory").glob("*.lean")):
        st_clusters[st_cluster(p.stem)].append(p.stem)

    # Non-Lean docs inventory
    docs_dirs = ["docs", "docs/tier4-proofs", "docs/archive", "paper30"]
    docs_inv = {}
    for d in docs_dirs:
        dp = ROOT / d
        if dp.exists():
            docs_inv[d] = sorted(
                (p.name, p.stat().st_size)
                for p in dp.iterdir()
                if p.is_file() and not (d == "docs" and p.name == "FILE_MAP.md")
            )

    # Broken doc references inside Lean files (excluding docs/FILE_MAP.md)
    broken_doc_refs: list[tuple[str, str]] = []
    for p in b6_files:
        if p.relative_to(B6_DIR).parts[0] == "Vendor":
            continue
        txt = p.read_text(encoding="utf-8")
        for ref in sorted(set(DOC_REF_RE.findall(txt))):
            if not (ROOT / ref).exists():
                broken_doc_refs.append((rel(p), ref))

    # tier4-proofs index coverage
    t4_dir = ROOT / "docs" / "tier4-proofs"
    t4_readme = (t4_dir / "README.md").read_text(encoding="utf-8") if (t4_dir / "README.md").exists() else ""
    t4_missing = sorted(
        p.name for p in t4_dir.glob("*.md") if p.name != "README.md" and p.name not in t4_readme
    ) if t4_dir.exists() else []

    root_mod_lines = len(ROOT_MOD.read_text(encoding="utf-8").splitlines())
    audit_lines = len(audit_txt.splitlines())
    total_b6_lines = sum(v[1] for v in groups.values())

    return {
        "b6_count": len(b6_files),
        "b6_lines": total_b6_lines,
        "root_mod_lines": root_mod_lines,
        "audit_lines": audit_lines,
        "gate_scanned": len(b6_files) + 1,
        "groups": dict(sorted(groups.items())),
        "forbidden_hits": forbidden_hits,
        "root_raw_imps": len(root_raw_imps),
        "root_dup_imps": root_dup_imps,
        "not_in_root_oai": len(not_in_root) - len(not_in_root_non_oai),
        "not_in_root_non_oai": [rel(p) for p in not_in_root_non_oai],
        "ungrouped": [rel(p) for p in ungrouped],
        "props_counts": props_counts,
        "oai_total": len(oai_files),
        "oai_reachable": len(oai_reachable),
        "oai_direct": oai_direct,
        "audit_total": len(audit_decls),
        "audit_unique": len(set(audit_decls)),
        "audit_dups": audit_dups,
        "audit_apos": audit_apos,
        "no_audit_mention": no_audit_mention,
        "st_clusters": {k: sorted(v) for k, v in sorted(st_clusters.items())},
        "docs_inv": docs_inv,
        "broken_doc_refs": broken_doc_refs,
        "t4_missing": t4_missing,
    }


def render_md(d: dict) -> str:
    lines: list[str] = []
    lines.append("# Repository File Map (Auto-Generated Ground Truth)")
    lines.append("")
    lines.append("> **Generated by `python3 scripts/repo_audit.py --write`. Do not edit by hand.**")
    lines.append("> Every count and path below is derived directly from `.lean` sources, `BirkarProblem6.lean`, `Props/*.lean`, and `Audit.lean`.")
    lines.append("> Hand-maintained narrative docs (`HANDOFF.md`, `LEVEL3-AGENDA.md`, `PROPOSITIONS.md`, `NOVELTY.md`, `EVIDENCE.md`, `FutureWork.md`) may be stale; verify facts against this map, the Lean files, and GitHub Actions CI.")
    lines.append("")
    lines.append("## 1. Summary Metrics")
    lines.append("")
    lines.append("| Metric | Value |")
    lines.append("| --- | ---: |")
    lines.append(f"| `BirkarProblem6/**/*.lean` | {d['b6_count']} files ({d['b6_lines']:,} lines) |")
    lines.append(f"| `BirkarProblem6.lean` | 1 file ({d['root_mod_lines']:,} lines, {d['root_raw_imps']} direct imports) |")
    lines.append(f"| `gate.sh`-scanned files | {d['gate_scanned']} |")
    lines.append(f"| `Audit.lean` `#print axioms` directives | {d['audit_total']} ({d['audit_unique']} unique, {d['audit_lines']:,} lines) |")
    lines.append(f"| Forbidden tokens (`sorry`/`admit`/`axiom`/`implemented_by`/`extern`/`native_decide`) | {len(d['forbidden_hits'])} |")
    lines.append(f"| Duplicate imports in `BirkarProblem6.lean` | {len(d['root_dup_imps'])} |")
    lines.append(f"| Duplicate `#print axioms` in `Audit.lean` | {len(d['audit_dups'])} |")
    lines.append(f"| Non-OAI files missing from `BirkarProblem6.lean` | {len(d['not_in_root_non_oai'])} |")
    lines.append(f"| `BirkarProblem6.lean` files missing from `Props/*.lean` | {len(d['ungrouped'])} |")
    lines.append(f"| `Vendor/OAI` reachable from non-`Props`/non-`OAI` code | {d['oai_reachable']} / {d['oai_total']} |")
    lines.append(f"| `Vendor/OAI` NOT transitively imported by `BirkarProblem6.lean` | {d['not_in_root_oai']} |")
    lines.append(f"| Broken `docs/*` refs inside non-Vendor Lean docstrings | {len(d['broken_doc_refs'])} |")
    lines.append(f"| `docs/tier4-proofs/*.md` missing from its `README.md` | {len(d['t4_missing'])} |")
    lines.append("")
    lines.append("## 2. Lean Directory Breakdown")
    lines.append("")
    lines.append("| Directory Group | Files | Lines |")
    lines.append("| --- | ---: | ---: |")
    for k, (cnt, nlines) in d["groups"].items():
        lines.append(f"| `{k}` | {cnt} | {nlines:,} |")
    lines.append("")
    lines.append("## 3. `Props/` CI Matrix Coverage")
    lines.append("")
    lines.append("| Group Root | Direct Imports |")
    lines.append("| --- | ---: |")
    for k, cnt in sorted(d["props_counts"].items()):
        lines.append(f"| `BirkarProblem6/Props/{k}.lean` | {cnt} |")
    lines.append("")
    if d["ungrouped"]:
        lines.append("**Ungrouped modules (in `BirkarProblem6.lean`, not in any `Props/*.lean`):**")
        for p in d["ungrouped"]:
            lines.append(f"- `{p}`")
        lines.append("")
    if d["not_in_root_non_oai"]:
        lines.append("**Non-OAI modules not transitively imported by `BirkarProblem6.lean`:**")
        for p in d["not_in_root_non_oai"]:
            lines.append(f"- `{p}`")
        lines.append("")
    lines.append("## 4. `Vendor/OAI` Direct Importers")
    lines.append("")
    lines.append(f"Only **{d['oai_reachable']} / {d['oai_total']}** files under `BirkarProblem6/Vendor/OAI/` are transitively imported by project proofs outside `Props/External.lean` and `Audit.lean`:")
    lines.append("")
    for p, cnt in d["oai_direct"]:
        lines.append(f"- `{p}` ({cnt} direct `Vendor.OAI` imports)")
    lines.append("")
    lines.append("## 5. `StringTheory/` Thematic Clusters")
    lines.append("")
    lines.append("`StringTheory/` is currently flat. Grouping for navigation:")
    lines.append("")
    for c, names in d["st_clusters"].items():
        lines.append(f"- **{c}** ({len(names)}): " + ", ".join(f"`{n}`" for n in names))
    lines.append("")
    lines.append("## 6. Audit & Hygiene Findings")
    lines.append("")
    if d["forbidden_hits"]:
        lines.append("**Forbidden tokens found:**")
        for h in d["forbidden_hits"]:
            lines.append(f"- `{h}`")
    else:
        lines.append("- Forbidden tokens in gate-scanned Lean code: **0**.")
    if d["audit_apos"]:
        lines.append(f"- `Audit.lean` directives containing apostrophes (parser trap in `gate.sh`): {len(d['audit_apos'])}")
        for a in d["audit_apos"][:20]:
            lines.append(f"  - `{a}`")
    if d["no_audit_mention"]:
        lines.append(f"- Non-Vendor/Props modules whose filename stem does not appear verbatim in `Audit.lean` ({len(d['no_audit_mention'])}; note ported modules may be audited by namespace instead of filename):")
        for p in d["no_audit_mention"]:
            lines.append(f"  - `{p}`")
    if d["t4_missing"]:
        lines.append("- `docs/tier4-proofs/*.md` missing from `docs/tier4-proofs/README.md`: " + ", ".join(f"`{m}`" for m in d["t4_missing"]))
    if d["broken_doc_refs"]:
        lines.append(f"- Broken `docs/*` citations inside non-Vendor Lean docstrings ({len(d['broken_doc_refs'])}):")
        for p, r in d["broken_doc_refs"]:
            lines.append(f"  - `{p}` -> `{r}`")
    lines.append("")
    lines.append("## 7. Non-Lean File Inventory")
    lines.append("")
    for dir_name, items in d["docs_inv"].items():
        total_b = sum(sz for _, sz in items)
        lines.append(f"### `{dir_name}/` ({len(items)} files, {total_b / 1024:.1f} KB)")
        lines.append("")
        lines.append("| File | Bytes |")
        lines.append("| --- | ---: |")
        for name, sz in items:
            lines.append(f"| `{name}` | {sz:,} |")
        lines.append("")
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true", help="Write docs/FILE_MAP.md")
    ap.add_argument("--check", action="store_true", help="Check docs/FILE_MAP.md freshness and structural invariants")
    args = ap.parse_args()

    data = collect()
    md = render_md(data)

    if args.write:
        OUT_FILE.parent.mkdir(parents=True, exist_ok=True)
        OUT_FILE.write_text(md, encoding="utf-8")
        print(f"Wrote {rel(OUT_FILE)} ({len(md.splitlines())} lines)")

    if args.check:
        errs = []
        if data["forbidden_hits"]:
            errs.append(f"Forbidden tokens: {data['forbidden_hits'][:5]}")
        if data["root_dup_imps"]:
            errs.append(f"Duplicate BirkarProblem6.lean imports: {data['root_dup_imps']}")
        if data["audit_dups"]:
            errs.append(f"Duplicate Audit.lean lines: {data['audit_dups']}")
        if data["ungrouped"]:
            errs.append(f"Ungrouped modules missing from Props/*.lean: {data['ungrouped']}")
        if data["not_in_root_non_oai"]:
            errs.append(f"Non-OAI modules missing from BirkarProblem6.lean: {data['not_in_root_non_oai']}")
        if data["t4_missing"]:
            errs.append(f"tier4-proofs files missing from README.md: {data['t4_missing']}")
        if not OUT_FILE.exists():
            errs.append(f"Missing {rel(OUT_FILE)}; run with --write")
        elif OUT_FILE.read_text(encoding="utf-8") != md:
            errs.append(f"{rel(OUT_FILE)} is stale; run python3 scripts/repo_audit.py --write")
        if errs:
            print("FAIL:")
            for e in errs:
                print("  -", e)
            return 1
        print("OK: repo_audit check passed.")

    if not args.write and not args.check:
        print(md)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
