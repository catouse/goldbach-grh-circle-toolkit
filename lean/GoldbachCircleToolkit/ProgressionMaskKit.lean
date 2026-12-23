import Mathlib.Data.Nat.Bitwise

/-!
# Arithmetic progressions in finite sets of natural numbers

A natural number encodes a finite set by its set bits, numbered from zero.
To find length `r + 1` arithmetic progressions of step `d`, intersect the
mask with its right shifts by `d, 2*d, …, r*d`. Each surviving bit gives
one starting point. Bounded searches use ordinary kernel reduction.

Independent Mathlib implementation by @allezgavin with OpenAI Codex.
-/

namespace GoldbachCircleToolkit.ProgressionMaskKit

/-- Bit `x` survives if all `r + 1` terms starting at `x` are set in `s`. -/
def starts (s d : ℕ) : ℕ → ℕ
  | 0 => s
  | r + 1 => starts s d r &&& (s >>> ((r + 1) * d))

/-- Test whether all step sizes from one through `t` have no surviving bits. -/
def clear (s r : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => clear s r t && (starts s (t + 1) r == 0)

/-- Characterize the set of starting points, including the cases `d = 0` and `r = 0`. -/
theorem testBit_starts_iff (s d r x : ℕ) :
    (starts s d r).testBit x = true ↔
      ∀ i : ℕ, i ≤ r → s.testBit (x + i * d) = true := by
  induction r with
  | zero => simp [starts]
  | succ r ih =>
    rw [starts, Nat.testBit_and, Bool.and_eq_true, ih, Nat.testBit_shiftRight,
      Nat.add_comm ((r + 1) * d) x]
    constructor
    · rintro ⟨h, hlast⟩ i hi
      by_cases heq : i = r + 1
      · exact heq.symm ▸ hlast
      exact h i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h (r + 1) (by omega)⟩

/-- A zero mask rules out precisely the progressions of this fixed step. -/
theorem starts_eq_zero_iff (s d r : ℕ) :
    starts s d r = 0 ↔
      ∀ x : ℕ, ¬ ∀ i : ℕ, i ≤ r → s.testBit (x + i * d) = true := by
  constructor
  · intro hz x hx
    have h := (testBit_starts_iff s d r x).2 hx
    simp [hz] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.zero_testBit]
    simpa using (show ¬ (starts s d r).testBit x = true from
      fun hx => h x ((testBit_starts_iff s d r x).1 hx))

/-- A bounded check gives an exact decision for all positive steps up to `t`. -/
theorem clear_iff (s r t : ℕ) :
    clear s r t = true ↔
      ∀ d : ℕ, 0 < d → d ≤ t →
        ∀ x : ℕ, ¬ ∀ i : ℕ, i ≤ r → s.testBit (x + i * d) = true := by
  induction t with
  | zero =>
    constructor
    · intro _ d hd h
      omega
    · intro _
      rfl
  | succ t ih =>
    rw [clear, Bool.and_eq_true, beq_iff_eq, ih, starts_eq_zero_iff]
    constructor
    · rintro ⟨h, hlast⟩ d hd hdt
      by_cases heq : d = t + 1
      · exact heq.symm ▸ hlast
      exact h d hd (by omega)
    · intro h
      exact ⟨fun d hd hdt => h d hd (by omega), h (t + 1) (by omega) (by omega)⟩

/-- For at most `n` bits, a progression of positive span has step at most `(n - 1) / r`. -/
theorem clear_all_iff {s r n : ℕ} (hs : s < 2 ^ n) (hr : 0 < r) :
    clear s r ((n - 1) / r) = true ↔
      ∀ d : ℕ, 0 < d →
        ∀ x : ℕ, ¬ ∀ i : ℕ, i ≤ r → s.testBit (x + i * d) = true := by
  rw [clear_iff]
  constructor
  · intro h d hd x hx
    have hlast := hx r le_rfl
    have hu : x + r * d < n := by
      by_contra hu
      have hpow : s < 2 ^ (x + r * d) :=
        lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hpow] at hlast
      contradiction
    have hbound : d ≤ (n - 1) / r := by
      apply (Nat.le_div_iff_mul_le hr).2
      rw [Nat.mul_comm]
      omega
    exact h d hd hbound x hx
  · intro h d hd _
    exact h d hd

end GoldbachCircleToolkit.ProgressionMaskKit
