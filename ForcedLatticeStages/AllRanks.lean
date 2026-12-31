import ForcedLatticeStages.Profile
import ForcedLatticeStages.FullRank

/-!
# Four-line lower bounds for every rank

A trial is an integral matrix with independent rows over ℚ and row residues
in a scaled plane code. For a rank-r trial its normalized volume raised to
the fourth power is the r-th root of the *square* of the sum of squared
minors. Comparisons below clear the root by raising to the power r.
-/

namespace ForcedLatticeStages.Example
open Averaging Harmonic MinorBounds

variable {E : Type} [Fintype E] {p q r : ℕ} [Fact p.Prime]
    {x : Quad (ZMod p)} {m : E → ZMod p} {A : Matrix (Fin r) E ℤ}

def color (e : Blocks q ≃ E) (i : E) := label (e.symm i)

omit [Fintype E] in
theorem labels (e : Blocks q ≃ E) : Labels e (color e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;>
    simp [color, first, second, third, fourth, label]

structure Trial (e : Blocks q ≃ E) (x : Quad (ZMod p)) (m : E → ZMod p)
    (A : Matrix (Fin r) E ℤ) : Prop where
  pos : 0 < r
  units : ∀ i, m i ≠ 0
  full : (over ℚ A).rank = r
  code : words (over (ZMod p) A) ≤ (evaluate x (color e) m).range

/-- Predicted fourth power of the optimum on one side in the large-p regime. -/
noncomputable def value (q : ℕ) {K : Type} [Field K] (x : Quad K) : ℕ := by
  classical
  exact if HarmonicPair x then 35*q^2 else 36*q^2

theorem value_harmonic (q : ℕ) (h : HarmonicPair x) : value q x = 35*q^2 := by
  classical
  exact ite_eq_left h

theorem value_other (q : ℕ) (h : ¬ HarmonicPair x) : value q x = 36*q^2 := by
  classical
  exact ite_eq_right h

theorem value_bounds (q : ℕ) (x : Quad (ZMod p)) :
    35*q^2 ≤ value q x ∧ value q x ≤ (6*q)^2 := by
  unfold value
  split <;> constructor <;> nlinarith

theorem product (h3 : (3 : ZMod p) ≠ 0) (hx : Distinct x) (q : ℕ) :
    1260*q^4 ≤ value q x * value q x.swap := by
  by_cases h : HarmonicPair x
  · rw [value_harmonic q h, value_other q (incompatible h3 hx h)]
    exact le_of_eq (by ring)
  · rw [value_other q h]
    exact (show 1260*q^4 = 36*q^2 * (35*q^2) by ring).le.trans
      (Nat.mul_le_mul_left _ (value_bounds q x.swap).1)

variable [LinearOrder E] {e : Blocks q ≃ E}

theorem Trial.no_loss (ha : Trial e x m A) (hq : 0 < q) (hx : Distinct x)
    (noLoss : ¬ (over (ZMod p) A).rank < r) :
    value q x ^ r ≤ minorSum A ^ 2 := by
  have full : (over (ZMod p) A).rank = r :=
    le_antisymm (by simpa using (over (ZMod p) A).rank_le_card_height) (le_of_not_gt noLoss)
  have dim := rank_le_two_of_code ha.code
  have pos := ha.pos
  rcases (show r = 1 ∨ r = 2 by omega) with hr|hr <;> subst r
  · rw [pow_one]
    exact (value_bounds q x).2.trans (Nat.pow_le_pow_left
      (minorSum_one_bound hq hx ha.units e (labels e) A ha.code full) 2)
  · obtain ⟨h, h'⟩ := minorSum_two_bound hq hx ha.units e (labels e) A ha.code full
    apply Nat.pow_le_pow_left
    by_cases hp : HarmonicPair x
    · rwa [value_harmonic q hp]
    · rw [value_other q hp]
      exact (Nat.mul_le_mul_right _ (by decide : 36 ≤ 38)).trans (h'.resolve_left hp)

theorem Trial.lower (ha : Trial e x m A) (hq : 0 < q) (hx : Distinct x)
    (large : 24*q ≤ p^2) : value q x ^ r ≤ minorSum A ^ 2 := by
  by_cases loss : (over (ZMod p) A).rank < r
  · have h := four_line_rank_loss A x (color e) m hx ha.units (blocks_card e).ge
      (labels_freq e (labels e)) ha.code ha.full loss large
    calc
      _ ≤ ((6*q)^2)^r := Nat.pow_le_pow_left (value_bounds q x).2 r
      _ = ((6*q)^r)^2 := by rw [← pow_mul, mul_comm 2, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left h 2
  · exact ha.no_loss hq hx loss

omit [Fact p.Prime] in
theorem small_cutoff (hp : 5 ≤ p) (small : p^2 < 24*q) : p^2 < 35*q^2 := by
  have h : 5*p < 24*q := by nlinarith
  nlinarith only [Nat.pow_lt_pow_left h (by decide : 2 ≠ 0), Nat.zero_le (q^2)]

theorem Trial.small (ha : Trial e x m A) (hq : 0 < q) (hx : Distinct x)
    (hp : 5 ≤ p) (small : p^2 < 24*q) : (p^2)^r < minorSum A ^ 2 := by
  by_cases loss : (over (ZMod p) A).rank < r
  · obtain ⟨dim, bound⟩ := four_line_matrix A x (color e) m hx ha.units
      (blocks_card e).ge (labels_freq e (labels e)) ha.code ha.full
    have h := scaled_rank_loss loss dim small.le le_rfl bound
    have lt : (4*p)^r < (p^2)^r :=
      Nat.pow_lt_pow_left (by nlinarith) ha.pos.ne'
    rw [mul_pow] at lt
    have H := Nat.lt_of_mul_lt_mul_left (lt.trans_le h)
    rw [← pow_mul, mul_comm 2, pow_mul]
    exact Nat.pow_lt_pow_left H (by decide)
  · exact (Nat.pow_lt_pow_left ((small_cutoff hp small).trans_le (value_bounds q x).1)
      ha.pos.ne').trans_le (ha.no_loss hq hx loss)

end ForcedLatticeStages.Example
