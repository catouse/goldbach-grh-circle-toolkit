import GoldbachCircleToolkit.ProgressionMaskKit

/-! Detect arithmetic progressions in small finite sets using masks. -/

namespace GoldbachCircleToolkit.ProgressionMaskKit.Examples

-- The mask with bits 1, 4, 7 and 9 set has one length-three progression of step three.
example : starts 658 3 2 = 2 := by decide +kernel
example : clear 658 2 2 = true := by decide +kernel
example : clear 658 2 3 = false := by decide +kernel

-- Numbers with up to three base-three digits, all zero or one.
theorem progressionMaskDemo : ∀ d : ℕ, 0 < d →
    ∀ x : ℕ, ¬ ∀ i : ℕ, i ≤ 2 → Nat.testBit 13851 (x + i * d) = true := by
  apply (clear_all_iff (s := 13851) (n := 14) (r := 2) (by decide) (by decide)).1
  decide +kernel

example : starts 41 0 5 = 41 := by decide +kernel
example : starts 41 3 0 = 41 := by decide +kernel
example : clear 0 4 12 = true := by decide +kernel

end GoldbachCircleToolkit.ProgressionMaskKit.Examples
