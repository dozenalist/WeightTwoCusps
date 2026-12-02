# Live `cusp_basis` benchmarks

The slowest successful call took **23.10 s** at weight 6, level 8, Conrey 5. Lean spent
**7.90 s** proving Fourier and pivot facts and **7.03 s** proving all-degree integrality.
Together those stages accounted for 62–66% of the declaration in each run. The PARI request
took **0.83 s**. For the one-dimensional full-level, Γ₀(2), and transport examples, the
PARI round trip was the largest individual stage.

## Basis construction

The suite times 12 successful basis constructions, one rejected cubic certificate and
four operations on constructed bases. It also checks 11 expected failures, including
the timed cubic case.

Times are milliseconds. Each column reports the median of three runs except for the
whole-command range. The last column identifies the stage with the largest median.
The cubic row measures time to the expected certificate failure. [Raw stage timings](../../benchmarks/cusp-basis/timings.json)

| Basis goal | Dimension | Whole command | Min–max | PARI request | Largest timed stage |
| --- | ---: | ---: | ---: | ---: | --- |
| Weight 3, level 2, principal, empty by parity | 0 | 196 | 189–250 | — | Local dimension-zero shortcut only |
| Weight 24, level 1, plain | 2 | 6,370 | 5,141–6,776 | 1,215 | Basis constructor and inverse minor, 2,013 |
| Same space, triangular | 2 | 4,665 | 4,138–5,395 | 854 | Fourier and pivot facts, 1,461 |
| Same space, integral | 2 | 5,450 | 5,314–6,196 | 685 | Integrality, 1,757 |
| Same space, both flags | 2 | 3,934 | 3,563–4,488 | 711 | Cuspidal membership, 1,157 |
| Weight 12, full modular group, triangular | 1 | 1,476 | 1,440–1,529 | 662 | PARI request, 662 |
| Weight 8, bundled Γ₀(2) | 1 | 1,465 | 1,410–2,047 | 674 | PARI request, 674 |
| Weight 12, level 1, transported via a linear equivalence | 1 | 1,249 | 1,229–1,382 | 639 | PARI request, 639 |
| Weight 4, level 16, corrected weight-two factors, triangular | 3 | 4,070 | 3,818–4,376 | 715 | Cuspidal membership, 1,179, followed by Fourier and pivot facts, 1,149 |
| Weight 3, level 8, Conrey 3, weight-one factor, triangular | 1 | 1,601 | 1,517–1,604 | 723 | PARI request, 723 |
| Weight 4, level 7, Conrey 2, ordinary basis **rejected** | 1 | 3,111 | 2,950–3,171 | 779 | Cyclotomic table certification, 2,132 |
| Weight 4, level 5, supplied membership witness | 1 | 1,376 | 1,225–1,398 | 696 | PARI request, 696 |
| Weight 6, level 8, Conrey 5, both flags | 4 | 23,099 | 21,166–26,266 | 827 | Fourier and pivot facts, 7,896 |

The four-dimensional case spent another 3,699 ms elaborating the basis constructor,
1,237 ms on the final membership proof and 584 ms preparing membership witnesses.
Confirming triangularity took 936 ms and the dimension bound took 369 ms. At weight 24,
the ordinary constructor and inverse-minor check took 2,013 ms, while the triangular
constructor took 893 ms. The triangular proof then discharged its separate pivot-order
obligation in 90 ms. At level 8 and weight 3, the imported membership theorem for the
weight-one product combination kept the membership stage to 21 ms. [Level-8 membership theorem](../LevelEightWeightOne.lean)

## Cost of using the basis

| Operation | Median (ms) | Min–max (ms) |
| --- | ---: | ---: |
| Certify and register four 100-term rows for weight 6, level 8 | 4,755 | 4,647–5,378 |
| Read degree 99 of the first cached row and prove it equals −221184 | 70 | 69–70 |
| Certify and register two 100-term rows for the triangular weight-24 basis | 4,599 | 4,375–5,325 |
| Reconstruct the weight-24 form with prefix `[0, 0, 1]` using that basis | 318 | 301–510 |

## Reproducing the measurements

Run from the package root with PARI/GP available. Lake builds the imports first.

```sh
lake lean Eisenstein/CuspBasis/Benchmarks.lean -- -j1
```

The three recorded runs used this command with the imports built.

```sh
lake env lean -j1 Eisenstein/CuspBasis/Benchmarks.lean
```

An additional check with `lake lean`, which also applies the workspace Lean options,
took 38.17 s on the four-dimensional case. Fourier and pivot proofs took 16.96 s and
integrality took 10.20 s in that run.

The recorded runs used Lean 4.35.0 on Windows, PARI/GP 2.19.0 under WSL, and an Intel Core
Ultra 7 256V on December 1, 2026. Each of the three successive runs started a fresh Lean
process. The file uses a fixed declaration order, so later cases can benefit from warm
caches. The four weight-24 flag timings describe that order. The four-dimensional basis
uses a local limit of 1,600,000 heartbeats.

Each labelled time measures elaboration of one command with asynchronous elaboration disabled.
The clock starts after imports. Each nonempty basis makes its own live request for 100
coefficients per vector. The request timer includes process startup, transport through the
Windows PowerShell/WSL adapter, GP search, JSON decoding and response validation.

Set `trace.cusp_basis.timing` to `true` on another declaration to see the same proof stages.
The Fourier stage checks the prefix and pivot facts used by the basis constructor. The
ordinary constructor also verifies the inverse Fourier minor. The triangular constructor
uses the increasing-pivot proof. The whole-command timer also includes work outside the
stage timers, such as preparing the generated syntax and checking the resulting declaration.
The optional `cusp_basis_simps` attribute and a subsequent coefficient lookup have their own
timers, as does reconstruction from three coefficients using the cached weight-24 basis.
[Benchmark source](Benchmarks.lean) · [Stage definitions](Tactic.lean)

## Where the tactic stops

| Application exercised | Outcome |
| --- | --- |
| Weight 2, level 37, principal character, dimension 2 | GP computes that ordinary same-level products span exactly one cusp dimension. The live search stops before Lean receives a candidate basis. |
| Weight 4, level 5, principal character, dimension 1 | GP finds the column, but the default membership proof leaves the goal open. With a cusp form and a proof that its function equals the catalogue column, `(membership := ...)` completes the same basis. |
| Weight 4, level 7, cubic character (Conrey 2), ordinary basis | GP returns a candidate. In the current checkout Lean’s packed cyclotomic product checker fails at a definitional equality with `Grid.unpackRows 4`. The failure also reproduced without timing instrumentation. |
| Same cubic character, `+integral` | The producer requires integer-valued factor characters and rational product coordinates. Here the selected factor character fails the first check, before Lean receives the table. |
| Weight 1 with a positive requested dimension | The product search requires weight at least 2. The level-8 weight-3 success uses a weight-one *factor* within an eligible total weight. |
| Direct `CuspForm (Gamma1 11) 2` goal | The bundled-space dispatcher handles `Gamma0` and the full modular group. The benchmark also exercises transport to another space given an explicit linear equivalence. |
| Symbolic level, weight or `Fin` size, or an unidentified character variable | The live request needs numeric parameters and an identified character. A named Conrey character supplies its label. Other presentations can supply a label and a character equality. |
| Weight 12, level 1, principal character, requested `Fin 2` | The dimension check rejects the incorrect index size. GP computes dimension 1. |

