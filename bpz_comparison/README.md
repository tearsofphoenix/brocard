# Comparison with BPZ 2023: drop-in subsection and ablation table

- `bpz_comparison.tex` is a drop-in `\subsection` for `paper_draft.tex`. It explains the three
  ingredients (m = 4, the weighted-box Siegel lemma, support restriction) and contains the
  ablation table `tab:ablation`. It is not yet included in the paper.
  To include it, add `\input{bpz_comparison/bpz_comparison}` just before
  `\section{Unified Reduction to Simultaneous Rational Approximation}`.
  Tested: three `pdflatex` passes, no undefined references, no overfull boxes.
- `ablation_table.py` reproduces every number in the table and asserts the closed forms:
  - the uniform-cube model gives BPZ's limit `17 − 12√2` at `m = 2`, `ε₀ = 2 − √2`;
  - with the weighted box and support restriction, `sup θ_Padé = (√m − 1)²/(m + 1)` at `ε₀ = m − √m`;
  - `max_m min{(√m − 1)²/(m + 1), 1/(m + 2)} = 1/6`, attained at `m = 4`.

```bash
python3 bpz_comparison/ablation_table.py
```
