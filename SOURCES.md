# Source snapshots

The table identifies the inputs used for this collection. Source commit IDs refer to the original projects. They need not exist as commits in this repository. The links identify associated papers where a concept DOI was available. The ZIP digests identify the actual inputs independently of the paper links.

| Note | Source commit or archive | Lean files | Paper |
|---|---|---:|---|
| I | `29661ddf3cc7a121dcc0e8ac52cceb997a3c012a` | 1 | [10.5281/zenodo.25434908](https://doi.org/10.5281/zenodo.25434908) |
| II | `450c7e1b6d6dcdb1f49d356b23506d2ba13781cf` | 64 | [10.5281/zenodo.25438490](https://doi.org/10.5281/zenodo.25438490) |
| III | `0585d892f6ba6b8c144359295d47f93d3cb96530` | 37 | [10.5281/zenodo.25440503](https://doi.org/10.5281/zenodo.25440503) |
| IV | `280753cabc16e6109ac38c796be9f09c190db94a` | 80 | [10.5281/zenodo.25452668](https://doi.org/10.5281/zenodo.25452668) |
| V | `d76f573decddba0d873182508b0c1b8c750abdd0` | 147 | [10.5281/zenodo.25465075](https://doi.org/10.5281/zenodo.25465075) |
| VI | `270d2ddba2740c3f9fbd21dcfba6c0b1d1e1bf82` | 137 | [10.5281/zenodo.25467356](https://doi.org/10.5281/zenodo.25467356) |
| VII | `bb7fabb7ed9150fccccee6c0671d4d5d0e5c35ed` | 31 | [10.5281/zenodo.25489536](https://doi.org/10.5281/zenodo.25489536) |
| VIII | `fc411bd9738d3be3e91fcf899ef9c84f3478e273` | 32 |[10.5281/zenodo.25494882](https://doi.org/10.5281/zenodo.25494882) |
| IX | `ca4e29b707cc1a6f0b41ffc784aafe036dbed9b3` | 126 | [10.5281/zenodo.25497906](https://doi.org/10.5281/zenodo.25497906) |
| X | `b528b89135a93b418ec9c82e20289c114dd17b39` | 133 | [10.5281/zenodo.25500461](https://doi.org/10.5281/zenodo.25500461) |
| XI | `b9af0b9652b9eccf2db31cdb77984896ea736ae9` | 29 | [10.5281/zenodo.25543169](https://doi.org/10.5281/zenodo.25543169) |
| XII | [PolySeam_Effective.zip](papers/12/PolySeam_Effective.zip) | 61 | [10.5281/zenodo.25645727](https://doi.org/10.5281/zenodo.25645727) · [Version 1](https://doi.org/10.5281/zenodo.25645728) · [PDF](papers/12/Joint_Concatenations_B.pdf) · [Supplement](papers/12/Joint_Concatenations_B.zip) |

For Notes I–X, all 788 Lean file occurrences, including repeated dependencies and alternative layouts, were compared byte for byte by digest with their input ZIPs. Those ten archives contain 360 distinct Lean file contents across the series. The 953 entries in the ten original checksum manifests were verified before packaging. Note I records its source commit in the original README. Notes II–X include source bundles in the original archives. Note XI was developed in this repository instead of being imported: its source commit is the verified head of the `integer-powers` branch, it has no input archive, and its twenty-nine Lean files are the twenty new modules together with nine modules reused unchanged from Note VII.

This repository is a source collection with one project root per note, selected reference outputs and a common launcher. The additional Lean checks for VI and VII are under `extras/` in the corresponding projects. Original drafts, historical Git bundles and compiled caches are omitted. The two source branches for IV and V used internal tag names. The commit identifiers above identify those snapshots exactly. A fresh combined Lean build was not run when assembling this collection.

Note XII includes the [paper and both archives](papers/12/). The 78 files in `notes/12/` reproduce the contents of `PolySeam_Effective.zip` under its top-level directory. The 61 Lean files comprise 60 modules and the example runner `Run.lean`. The original README describes the snapshot before release. It is preserved verbatim so the manifest matches the digest printed in Section 8.3.

## Input archives

These SHA-256 checksums refer to the original ZIPs. To check this working tree, run `python3 integrity.py`.

```text
204ba3947d2f29854eccf592bc89a2b8b8bf0b8fe8855f8260ae563a212ffe1e  Fibonacci_Seam_Lean_25434909.zip
d7960dfbbc63d747b577b853882e2670023466e410286aab822eee299f64d1fe  Lambert_Seam_Lean.zip
98693e4966cd44cb86f399e29ca87550adc1b127ca8cf353f363933634c6c729  Rational_Seam_Lean.zip
7bc58d9ac8c34b4699d522090522db5261f702cfd76e1f5339fa32f090b316c2  Teorema_A_estrella_Lean.zip
a38d7cbbf259eeb0e5c8aa0a2091f116798e4766e20f39ad1743f154f00ef424  Independencia_Costuras_Lean.zip
9e77c2e7b133475ce292901e70b84040f0aefa40ee7a2559e34adaaf51ada48f  Nishioka_Fredholm_Lean.zip
2ce659de3a9d078cea19fade2ca5476625e0e5e2f6b544f2178245224e4586a6  Digital_Seams_Lean.zip
b7dc6e65395c6988c587003b41b720e163f6dae51119b1f0f8da170f92776482  Josephus_Seam_Lean.zip
03f06e662ea52703df75f35da7ba6fe77fa27de3ee8d5c7be90fbb901f827eb4  Rows_Seam_Lean.zip
530ffe08e05657ee8239a36f8d8cd01844ab56ffde08ba0a62f298ff0f7a1ceb  Rows_PQ_Lean.zip
cf58de61fbe176e5516c5ff8f4e0ce33322db0e312527d7e3d411c9b4342affa  PolySeam_Effective.zip
```
