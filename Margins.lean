/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Slice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational estimates used in the radius-two construction.
The averaging and the Latin-square incidence counts are proved on paper. -/
namespace Johnson

/-- The even-distance kernel mass is 8. -/
theorem allowed_margin (t : ℚ) (ht : 12 ≤ t) :
    0 < 1 - 8 * ((3/4) * (2 / (t+2))) := by
  have h : 0 < t + 2 := by linarith
  field_simp
  linarith

/-- The difference between the far negative and retained positive terms. -/
theorem correction_bound (t : ℚ) (ht : 12 ≤ t) :
    8 / (t-2) - 8 * (t-4) / ((t+2)*(t-1)) ≤ 2/5 := by
  have h₁ : 0 < t - 2 := by linarith
  have h₂ : 0 < t + 2 := by linarith
  have h₃ : 0 < t - 1 := by linarith
  have hs : 0 ≤ t - 12 := by linarith
  have hc : 0 ≤ (t-12)^3 := by positivity
  field_simp
  linarith [sq_nonneg (t-12)]

/-- The centre colour keeps strictly positive mass for all three possible
numbers of repeated symbols in the target rectangle. -/
theorem centre_margin (t q : ℚ) (ht : 12 ≤ t) (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    0 < 1 - q / 4 - (3/4) * (1 + q/t) *
      ((8 - 4*q)/t + 8/(t-2) - 8*(t-4)/((t+2)*(t-1))) := by
  have ht' : 0 < t := by linarith
  have hn : 0 ≤ q := by rcases hq with h|h|h <;> linarith
  have hm : 0 ≤ (3/4 : ℚ) * (1+q/t) := by positivity
  have hb := mul_le_mul_of_nonneg_left (correction_bound t ht) hm
  have he : 0 < 1 - q/4 - (3/4) * (1+q/t) * ((8-4*q)/t + 2/5) := by
    rcases hq with h|h|h <;> subst q <;> field_simp <;>
      linarith [sq_nonneg (t-12)]
  linarith only [hb, he]

end Johnson
