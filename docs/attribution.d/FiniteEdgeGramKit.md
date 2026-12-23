# Finite Gram bounds for weighted graphs

Contributed by @allezgavin under Apache-2.0. OpenAI GPT-6 assisted with the Lean 4.36.0 implementation through Codex CLI 0.179.0.

The finite edge forms in [@zhengjieji’s public work](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/108bb05fa95a51e075593ded353533b15ee7baf1/lean/Conjectures/Goldbach/AgocHighdegZzetaSevenAllspaceUniversalConjecture/Part008.lean) motivated the question. The vector bound and the integer autocorrelation certificate were implemented independently using Mathlib. No upstream proof text was incorporated. The proofs require only standard Mathlib axioms.

`of_vectors` sums the same positive semidefinite form over a family of test functions. `two_cells` takes opposite signs on the two parts of a bipartite graph. `quadratic_edges_thirteen` uses translates of the function taking values 6 at zero, −2 on nonzero squares and 1 elsewhere in ℤ/13ℤ. Its squared norm is 66 and its autocorrelation is −25 on every allowed difference.

[Module](../../lean/GoldbachCircleToolkit/FiniteEdgeGramKit.lean) · [Trace-one example](../../lean/Examples/FiniteEdgeGramKitDemo.lean)
