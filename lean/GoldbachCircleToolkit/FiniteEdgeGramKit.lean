import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Finite Gram bounds for weighted graphs

`of_vectors` sums a positive semidefinite form over the coordinates of
a finite vector representation. The edge weights may have either sign.
`two_cells` handles a bipartite support. For labels modulo 13,
`quadratic_edges_thirteen` uses translates of an integer vector with
squared norm 66 and inner product -25 on nonzero quadratic differences.

Independent Mathlib implementation by @allezgavin with OpenAI Codex.
The graph question was motivated by the public finite edge forms of
@zhengjieji in goldbach-proofs, commit 108bb05fa.
Released under Apache-2.0.
-/

namespace GoldbachCircleToolkit.FiniteEdgeGramKit

open Finset

variable {I T : Type*} [Fintype I] [Fintype T]

/-- A family of vectors of common squared norm gives an upper bound on the
sum of supported entries of a positive semidefinite form. -/
theorem of_vectors (D : I → ℝ) (A : I → I → ℝ)
    (pos : ∀ f : I → ℝ, 0 ≤ (∑ i, D i * (f i * f i)) +
      ∑ i, ∑ j, A i j * (f i * f j))
    (v : I → T → ℝ) (d c : ℝ)
    (diag : ∀ i, ∑ t, v i t * v i t = d)
    (off : ∀ i j, A i j ≠ 0 → ∑ t, v i t * v j t = -c) :
    c * (∑ i, ∑ j, A i j) ≤ d * ∑ i, D i := by
  have h := sum_nonneg (s := (univ : Finset T))
    (fun t _ => pos (fun i => v i t))
  rw [sum_add_distrib] at h
  have hD : (∑ t, ∑ i, D i * (v i t * v i t)) = (∑ i, D i) * d := by
    rw [sum_comm, sum_mul]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, diag]
  have hA : (∑ t, ∑ i, ∑ j, A i j * (v i t * v j t)) =
      (∑ i, ∑ j, A i j) * (-c) := by
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
    by_cases he : A i j = 0
    · simp only [he, zero_mul]
    rw [off i j he]
  rw [hD, hA, mul_neg, ← sub_eq_add_neg, sub_nonneg] at h
  rw [mul_comm c, mul_comm d]
  exact h

/-- A sign change reverses every edge joining two distinct cells. -/
theorem two_cells (D : I → ℝ) (A : I → I → ℝ)
    (pos : ∀ f : I → ℝ, 0 ≤ (∑ i, D i * (f i * f i)) +
      ∑ i, ∑ j, A i j * (f i * f j))
    (label : I → Bool) (edges : ∀ i j, A i j ≠ 0 → label i ≠ label j) :
    (∑ i, ∑ j, A i j) ≤ ∑ i, D i := by
  let v : I → Unit → ℝ := fun i _ => if label i then 1 else -1
  have h := of_vectors D A pos v 1 1
  rw [one_mul, one_mul] at h
  refine h (fun i => ?_) (fun i j a => ?_)
  · cases hi : label i <;> simp [v, hi]
  · have hne := edges i j a
    cases hi : label i <;> cases hj : label j <;> simp_all [v]

/-- Integer coordinates of a separating vector for the Paley graph of order 13. -/
def score (x : ZMod 13) : ℤ :=
  if x = 0 then 6 else if x^6 = 1 then -2 else 1

set_option maxHeartbeats 900000 in
private theorem score_table :
    ∀ x : ZMod 13, (∑ t : ZMod 13, score t * score (t + x)) =
      if x = 0 then 66 else if x^6 = 1 then -25 else 14 := by
  decide

/-- The exact autocorrelation of the integer vector, cast to the reals. -/
theorem correlation (a b : ZMod 13) :
    (∑ t : ZMod 13, (score (t+a) : ℝ) * score (t+b)) =
      (↑(if b-a = 0 then 66 else if (b-a)^6 = 1 then -25 else (14:ℤ)) : ℝ) := by
  rw [← score_table, Int.cast_sum]
  simp only [Int.cast_mul]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro t
  simp [add_assoc, add_comm a]

/-- Bound the weighted edge sum when the support maps into the Paley graph of order 13. -/
theorem quadratic_edges_thirteen (D : I → ℝ) (A : I → I → ℝ)
    (pos : ∀ f : I → ℝ, 0 ≤ (∑ i, D i * (f i * f i)) +
      ∑ i, ∑ j, A i j * (f i * f j))
    (label : I → ZMod 13)
    (edges : ∀ i j, A i j ≠ 0 → (label j - label i)^6 = 1) :
    25 * (∑ i, ∑ j, A i j) ≤ 66 * ∑ i, D i := by
  refine of_vectors D A pos (T := ZMod 13) (fun i t => score (t + label i)) 66 25
    (fun i => ?_) (fun i j a => ?_)
  · rw [correlation]
    norm_num
  · have e := edges i j a
    have ne : label j - label i ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 6 ≠ 0)] at e
      exact (by decide : (0 : ZMod 13) ≠ 1) e
    rw [correlation, ite_eq_right ne, ite_eq_left e]
    norm_num

end GoldbachCircleToolkit.FiniteEdgeGramKit
