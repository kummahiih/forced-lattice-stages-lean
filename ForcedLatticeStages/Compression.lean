import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determinant comparisons for compression (§§6–6a)

Here d is the square of the cardinality of the fixed subcode, and R is the
square of the optimal normalized volume divided by the modulus squared.
An admissible rank-r trial has squared volume at least d R^r. These are
local comparison lemmas. The module does not postulate existence of a
minimizer or prove admissibility of the geometric modifications.
-/

namespace ForcedLatticeStages.Compression

variable {d R D B : ℝ} {r : ℕ}

/-- A coordinate with zero residue cannot consume a free dimension if the
lower-rank trial has unchanged determinant. -/
theorem remove_axis (hd : 0 < d) (hp : 0 < R) (hr : R < 1)
    (best : D = d * R^(r+1)) (remove : d * R^r ≤ D) : False := by
  rw [best, pow_succ, ← mul_assoc] at remove
  exact (mul_lt_of_lt_one_right (mul_pos hd (pow_pos hp r)) hr).not_ge remove

/-- Equality case of the two copy operations, with contributions from
neither, only the first, only the second, and both columns respectively. -/
theorem copy_iff (z i j both : ℝ) (nn : 0 ≤ both) :
    (z + i + j + both ≤ z + 2*i ∧ z + i + j + both ≤ z + 2*j) ↔
      both = 0 ∧ i = j := by
  constructor
  · rintro ⟨h, h'⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> linarith

/-- Once proportionality has been proved, equal positive contributions
force the proportionality factor to be a sign. -/
theorem sign {x i : ℝ} (hi : 0 < i) (h : x^2 * i = i) : x = 1 ∨ x = -1 := by
  have e : (x-1)*(x+1) = 0 := by
    have := mul_right_cancel₀ hi.ne' (show x^2 * i = 1 * i by simpa using h)
    linarith
  rcases mul_eq_zero.mp e with u|u
  · left; linarith
  · right; linarith

/-- Discrete version of the strict concavity step. Only the two neighboring
integer trials are needed. Their squared volumes multiply to D² − B²,
whereas the product of their required lower bounds is exactly D². -/
theorem no_mixed (hd : 0 ≤ d) (hr : 0 ≤ R) (hb : B ≠ 0)
    (best : D = d * R^(r+1)) (fewer : d * R^(r+2) ≤ D - B)
    (more : d * R^r ≤ D + B) : False := by
  have h := mul_le_mul fewer more (mul_nonneg hd (pow_nonneg hr r))
    ((mul_nonneg hd (pow_nonneg hr (r+2))).trans fewer)
  have he : d * R^(r+2) * (d * R^r) = D^2 := by rw [best]; ring
  rw [he] at h
  nlinarith only [h, sq_pos_of_ne_zero hb]

/-- Comparison with a trial tying w+1 formerly free coordinates. -/
theorem free_bound {w : ℕ} (hd : 0 < d) (hr : 0 < R)
    (best : D = d * R^(r+w)) (tie : d * R^r ≤ (w+1 : ℝ) * D) :
    1 ≤ (w+1 : ℝ) * R^w := by
  apply le_of_mul_le_mul_left _ (mul_pos hd (pow_pos hr r))
  rw [mul_one]
  rw [best, pow_add] at tie
  exact tie.trans_eq (by ring)

end ForcedLatticeStages.Compression
