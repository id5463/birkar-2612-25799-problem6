# paper30：Weierstrass 椭圆 Calabi–Yau 截面–判别式除子规则（37 页中文稿）

本目录镜像自 `id5463/birkar-problem6-paper` 本地 `main` 提交 `d1df5dd`（已按 `birkar-2612-25799-problem6` 提交 `1e6c2f0` / PR #70–#76 / CI `51925345631` 同步），以 Δ = 4f³ + 27g² 的“前等后松”三对象链条（① 几何判别除子 ≡ ② Sylvester 余核 ⇒ ③ 算术张量高度比较）串联全篇。

## 文件
- `main.tex`：主稿源码（`ctexart`，保留 8 章主体结构 + 附录 A 形式化账单）
- `refs.tex`：紧凑内联 `thebibliography`（12 条，无需 BibTeX/Biber）
- `main.pdf`：XeLaTeX 编译成品（37 页，0 错误、0 未定义引用、0 Overfull hbox、0 缺字）

## 编译方式
```bash
cd paper30
xelatex main.tex
xelatex main.tex
```
中文需使用 **XeLaTeX**（`pdflatex` 不支持）。仅依赖 `amsmath`、`amssymb`、`amsthm`、`booktabs`、`hyperref`、`microtype`。
