import GoldbachCircleToolkit.FiniteEdgeGramKit

/-! A bound for a trace-one form whose nonzero edges have quadratic differences. -/

namespace GoldbachCircleToolkit.FiniteEdgeGramKit.Examples

open Finset

theorem finiteEdgeGramDemo {I : Type*} [Fintype I] (D : I → ℝ) (A : I → I → ℝ)
    (pos : ∀ f : I → ℝ, 0 ≤ (∑ i, D i * (f i * f i)) +
      ∑ i, ∑ j, A i j * (f i * f j))
    (trace_one : ∑ i, D i = 1) (label : I → ZMod 13)
    (edges : ∀ i j, A i j ≠ 0 → (label j - label i)^6 = 1) :
    (∑ i, ∑ j, A i j) ≤ 66 / 25 := by
  have h := quadratic_edges_thirteen D A pos label edges
  rw [trace_one, mul_one, mul_comm] at h
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 25)).mpr h

end GoldbachCircleToolkit.FiniteEdgeGramKit.Examples
