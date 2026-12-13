# Timing `cusp_basis`

## Selection without a run equation

The [total-search benchmark](../../benchmarks/cusp-basis/total-search.lean) times the
two executable calls and the bare and attributed declarations separately. Run
`lake env lean -j1 benchmarks/cusp-basis/total-search.lean` after building the library.
All four measurements use the ordinary selector with `preferCertifiable := true`.
The declarations apply the general success theorem and leave the rows symbolic.

| Level | Weight | Dimension | Search (ms) | Through degree 99 (ms) | Bare (ms) | With attribute (ms) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 40 | 3 | 128 | 122 | 152 | 90 |
| 1 | 72 | 6 | 740 | 1160 | 38 | 75 |
| 4 | 6 | 1 | 71 | 13 | 61 | 40 |

These are rounded measurements from one run after imports in a single Lean
4.35.0 process on Windows. Caches warm up between commands. At weight 40,
proving the degree-99 numeral in the last row took an additional 1035 ms.
Host load matters. With other work running concurrently, the attributed
weight-40 and weight-72 declarations took 112 ms and 97 ms respectively.
The benchmark checks the numerical pivots and the identity of the generated
prefixes with `Search.selectedPrefix`. It also reports the axioms of the
declarations and coefficient theorems.

For a fresh Lean process, set `CUSP_BASIS_SPACE` to `40`, `72` or `level4`
and `CUSP_BASIS_BENCH` to `search`, `expansion`, `bare` or `rows`.
The `rows` measurement includes the attribute. Printing and proving a specific
numeral are excluded from the declaration timing.

