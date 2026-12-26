# Joint algebraic independence of polynomial concatenations in a fixed base

**Alfonso Diego Larsen** · Note XII · 25 December 2026

**Zenodo** · Version 1 [10.5281/zenodo.25645728](https://doi.org/10.5281/zenodo.25645728) · All versions [10.5281/zenodo.25645727](https://doi.org/10.5281/zenodo.25645727)

| File | Contents |
| --- | --- |
| [Paper](Joint_Concatenations_B.pdf) | The statement and proofs, including the effective exponent and the special bound for squares and triangular numbers |
| [Complete supplement](Joint_Concatenations_B.zip?raw=true) | PDF, LaTeX source, figure, certificates, Python checks, Lean project and audit logs |
| [Lean project](PolySeam_Effective.zip?raw=true) | Standalone formalization with the same sources and logs as the full supplement |

[Browse the formalization](../../notes/12/) or run `bash verify.sh 12` from the repository root. The starting points are [Theorem.lean](../../notes/12/PolySeam/Theorem.lean#L50) and [Effective.lean](../../notes/12/PolySeam/Effective.lean#L36).

## Reproduce the numerical checks

Extract the complete supplement and run the following commands inside `Joint_Concatenations_B/`.

```bash
sha256sum -c SHA256SUMS
python3 Verificar_concatenaciones.py
python3 Check_examples.py
python3 Verify_Appendix_B.py
python3 PolySeam_Effective/check_pair.py
```

The formalization establishes the effective bound by an algorithm using consecutive cuts. The determinant construction in Appendix B and the exponent $31$ in Section 7 have separate proofs in the paper.
