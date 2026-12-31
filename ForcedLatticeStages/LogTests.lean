import ForcedLatticeStages.FirstSlope
import ForcedLatticeStages.Fiber

/-!
# From determinants to real slopes

Use first slopes of integral rows in the projection and in the scaled dual
of the section. The dual formula for the last slope is used as a convention
here. Comparing with the primal polygon is a separate geometric problem.
-/

namespace ForcedLatticeStages.Metric
open MinorBounds

variable {E : Type} [Fintype E] {p r s : ℕ} {P Q : (E → ℤ) → Prop}
    {A : Matrix (Fin r) E ℤ} {B : Matrix (Fin s) E ℤ}

def spectrum (P : (E → ℤ) → Prop) : Set ℝ := slopes (fun _ A => ∀ i, P (A.row i))

noncomputable def firstRate (P : (E → ℤ) → Prop) : ℝ := sInf (spectrum P)

noncomputable def first (L : AddSubgroup (E → ℤ)) : ℝ := firstRate (· ∈ L)

/-- Last slope in the dual convention, for lattices containing pℤ^E. -/
noncomputable def last (p : ℕ) (L : AddSubgroup (E → ℤ)) : ℝ :=
  Real.log p / Real.log 2 - firstRate (annihilates p L)

theorem least (h : (spectrum P).Nonempty) : IsLeast (spectrum P) (firstRate P) := by
  obtain ⟨x,hx⟩ := exists_isLeast _ h
  rw [firstRate, show sInf (spectrum P) = x from hx.csInf_eq]
  exact hx

theorem spectrum_of_vector {z : E → ℤ} (hz : z ≠ 0) (h : P z) :
    (spectrum P).Nonempty := by
  let X : Matrix (Fin 1) E ℤ := Matrix.of (fun _ => z)
  have ind : LinearIndependent ℚ (over ℚ X).row := by
    rw [linearIndependent_unique_iff]
    intro he
    apply hz
    ext i
    have := congrFun he i
    change (z i : ℚ) = 0 at this
    exact_mod_cast this
  exact ⟨_,1,X,by decide,ind.rank_matrix.trans (Fintype.card_fin _), fun _ => h,rfl⟩

theorem log_identity (hr : 0 < r) (A : Matrix (Fin r) E ℤ) :
    Real.log (volumeSq A) = slope A * (2 * (r : ℝ) * Real.log 2) :=
  (div_mul_cancel₀ _ (denominator_pos hr).ne').symm

theorem clears_iff [LinearOrder E] (hp : 0 < p) (ha : Rows P A) (hb : Rows Q B) :
    Example.Clears p A B ↔ Real.log p / Real.log 2 - slope A < slope B := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hA : 0 < (volumeSq A : ℝ) := by exact_mod_cast volumeSq_pos ha.2.1
  have hB : 0 < (volumeSq B : ℝ) := by exact_mod_cast volumeSq_pos hb.2.1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0 < (r : ℝ) := by exact_mod_cast ha.1
  have hs : 0 < (s : ℝ) := by exact_mod_cast hb.1
  have scale : 0 < 4 * (r : ℝ) * s * Real.log 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hr) hs) h2
  rw [Example.Clears, ← volumeSq_eq_minorSum, ← volumeSq_eq_minorSum,
    ← Nat.cast_lt (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [← Real.log_lt_log_iff (pow_pos (pow_pos hp' _) _)
    (mul_pos (pow_pos (pow_pos hA _) _) (pow_pos (pow_pos hB _) _)),
    Real.log_mul (pow_pos (pow_pos hA _) _).ne' (pow_pos (pow_pos hB _) _).ne']
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, log_identity ha.1 A, log_identity hb.1 B]
  have cancel := div_mul_cancel₀ (Real.log p) h2.ne'
  have key := congrArg (fun t => 4 * (r : ℝ) * s * t) cancel
  conv_rhs => rw [← mul_lt_mul_iff_right₀ scale]
  constructor <;> intro h <;> linarith only [h, key]

theorem test_iff [LinearOrder E] {K L : AddSubgroup (E → ℤ)} (hp : 0 < p)
    (hk : (spectrum (annihilates p K)).Nonempty) (hl : (spectrum (· ∈ L)).Nonempty) :
    Test p K L ↔ last p K < first L := by
  have a := least hk
  have b := least hl
  constructor
  · intro test
    obtain ⟨r,A,hr,hf,hP,hA⟩ := a.1
    obtain ⟨s,B,hs,hg,hQ,hB⟩ := b.1
    have ha : Rows (annihilates p K) A := ⟨hr,hf,hP⟩
    have hb : Rows (· ∈ L) B := ⟨hs,hg,hQ⟩
    rw [last,first,← hA,← hB]
    exact (clears_iff hp ha hb).mp (test ha hb)
  · intro h r s A B ha hb
    apply (clears_iff hp ha hb).mpr
    have h₁ := a.2 (show slope A ∈ spectrum _ from ⟨r,A,ha.1,ha.2.1,ha.2.2,rfl⟩)
    have h₂ := b.2 (show slope B ∈ spectrum _ from ⟨s,B,hb.1,hb.2.1,hb.2.2,rfl⟩)
    exact (sub_le_sub_left h₁ _).trans_lt (h.trans_le h₂)

end ForcedLatticeStages.Metric
