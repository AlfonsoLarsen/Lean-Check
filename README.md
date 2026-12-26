# The Seam Method · Lean 4

[![Verify Lean](https://github.com/AlfonsoLarsen/Lean-Check/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/AlfonsoLarsen/Lean-Check/actions/workflows/verify.yml)

**Alfonso Diego Larsen** · Notes I–XII · Formal proofs in number theory

## Note XII · Joint algebraic independence of polynomial concatenations in a fixed base

**Zenodo** · Version 1 [10.5281/zenodo.25645728](https://doi.org/10.5281/zenodo.25645728) · All versions [10.5281/zenodo.25645727](https://doi.org/10.5281/zenodo.25645727)

[Read the paper](papers/12/Joint_Concatenations_B.pdf) · [Browse the Lean project](notes/12/) · [Download Lean](papers/12/PolySeam_Effective.zip?raw=true) · [Download the complete supplement](papers/12/Joint_Concatenations_B.zip?raw=true)

For a fixed integer base, the concatenations are jointly algebraically independent over the algebraic numbers when the polynomials take positive integer values on all positive integers, have positive degree and have distinct pairs of degree and leading coefficient. Lean 4 verifies [joint independence](notes/12/PolySeam/Theorem.lean#L50) and [an effective height bound](notes/12/PolySeam/Effective.lean#L36). The sharper exponent $K=31$ for decimal squares and triangular numbers through degree two has a separate paper proof with integer certificates.

Run `bash verify.sh 12` from the repository root to check the formalization and the computed example.

## Earlier notes

Each note is a separate Lake project. Start with [Note I](notes/01/FibonacciProof.lean) for a single-file proof, [Note X](notes/10/Rows/Independence.lean) for the theorem on lacunary rows at nonintegral rational ratios, or [Note XI](notes/11/Theorem.lean) for the algebraic independence of the digit-concatenation constants of all the integer powers. [Instrucciones en español](LEEME.md).

## Reproduce a proof

Use Linux or Ubuntu under WSL, with [Elan](https://github.com/leanprover/elan), Git, Bash, Python 3.10+, GNU coreutils, grep and diff. Run these commands from the repository root after cloning or extracting the ZIP.

```bash
python3 integrity.py
bash verify.sh 01
```

Replace `01` with a note number, for example `bash verify.sh 10`. To run all twelve in order, use `bash verify.sh all`. The first run needs a network connection to fetch the toolchain and Mathlib. Every project has a separate build directory. Run one at a time if disk space is limited. Set `LEAN_NUM_THREADS=1` to reduce parallelism.

The offline integrity check compares the distributed files with their SHA-256 manifest. The second command fetches the pinned Mathlib cache and runs the selected project's build and audit commands. Look for `PASS: Note 01` and a zero exit status. A failure stops the run. If you report a problem, include the note number, OS, command, and first error.

## Proof index

| Note | Subject | A declaration to inspect |
|---|---|---|
| I · 01 | Reciprocal Fibonacci sums | [`fibonacci_noninteger_ratio`](notes/01/FibonacciProof.lean#L2671) |
| II · 02 | Lambert subseries | [`lambert_noninteger_ratio`](notes/02/Lambert/Main.lean#L13) |
| III · 03 | Theorem A · rational functions | [`seam_rational_function`](notes/03/Seam/Main.lean#L13) |
| IV · 04 | Theorem A* · finite masks | [`masks_of_class`](notes/04/Star/MasksClass.lean#L193) |
| V · 05 | Algebraic independence of Lambert moments | [`lambert_moments_algebraic_independent`](notes/05/AI/All.lean#L59) |
| VI · 06 | Nishioka’s question on Fredholm series | [`nishioka_original`](notes/06/F/Original.lean#L32) |
| VII · 07 | Champernowne and Besicovitch decimals | [`champernowne_besicovitch`](notes/07/Seam.lean#L47) |
| VIII · 08 | Josephus generating functions | [`josephus_independent`](notes/08/Jose/Main.lean#L64) |
| IX · 09 | Lacunary Fibonacci rows at 3/2 | [`fibonacci_rows_algebraicIndependent`](notes/09/Rows/Independence.lean#L100) |
| X · 10 | Lacunary rows at rational P/Q | [`fibonacci_rows_PQ`](notes/10/Rows/Independence.lean#L117) |
| XI · 11 | Digit concatenation of every integer power | [`integer_powers_independent`](notes/11/Theorem.lean#L32) |
| XII · 12 | [Polynomial concatenations in a fixed base](papers/12/Joint_Concatenations_B.pdf) | [`polynomialConcat_measure_effective`](notes/12/PolySeam/Effective.lean#L36) |

## Scope and provenance

All twelve projects pin Lean 4.37.1 and Mathlib v4.37.1 at revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Keep the Lake manifests intact. [Source snapshots and paper links](SOURCES.md) document the individual inputs. Modules shared by several notes are kept in each project for independent replay.

The verification target is the formal statement with its declared hypotheses. Read the linked declarations and the output of `#print axioms`. The scripts run the original proof entry points and associated checks. Some projects also run `leanchecker` or numerical controls. These checks differ by note. A historical audit file is a reference for comparison. A successful run concerns the checked declarations, without certifying claims in the accompanying prose.

The exploratory work on Euler’s constant is outside this collection.

## Acknowledgments

ChatGPT and Codex (OpenAI) and Claude (Anthropic) assisted in the research and formalization. Lean and Mathlib are obtained separately under their respective licenses.
