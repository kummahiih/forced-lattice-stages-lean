import ForcedLatticeStages.CauchyBinet
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gram determinants and the least integral row slope

All comparisons use the Euclidean metric on the coordinate space. There
is no bound on entries. At each fixed positive rank the squared volumes
are positive integers. Since a full row rank cannot exceed the number of
coordinates, a nonempty family of trials attains a least slope.
-/

namespace ForcedLatticeStages.Metric

open Matrix MinorBounds

variable {E : Type*} [Fintype E] {r : ℕ}

/-- Squared Euclidean volume of the parallelepiped spanned by the rows. -/
noncomputable def volumeSq (A : Matrix (Fin r) E ℤ) : ℕ := (A * Aᵀ).det.natAbs

theorem volumeSq_eq_minorSum [LinearOrder E] (A : Matrix (Fin r) E ℤ) :
    volumeSq A = minorSum A := by
  rw [volumeSq, ← minorSum_eq_gram, Int.natAbs_natCast]

/-- The absolute value in the definition loses no sign, even for dependent rows. -/
theorem volumeSq_cast (A : Matrix (Fin r) E ℤ) : (volumeSq A : ℤ) = (A * Aᵀ).det := by
  let _ := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  rw [volumeSq_eq_minorSum, minorSum_eq_gram]

theorem volumeSq_pos {A : Matrix (Fin r) E ℤ} (full : (over ℚ A).rank = r) :
    0 < volumeSq A := by
  let G := over ℚ A * (over ℚ A)ᵀ
  have ind : LinearIndependent ℚ G.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row, Fintype.card_fin]
    exact (Matrix.rank_self_mul_transpose _ |>.trans full).symm
  have ne := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp ind)).ne_zero
  apply Int.natAbs_pos.mpr
  intro hz
  apply ne
  change (A.map (Int.castRingHom ℚ) * (A.map (Int.castRingHom ℚ))ᵀ).det = 0
  rw [← Matrix.transpose_map, ← Matrix.map_mul]
  change ((Int.castRingHom ℚ).mapMatrix (A * Aᵀ)).det = 0
  rw [← RingHom.map_det, hz, map_zero]

theorem gram_pos {A : Matrix (Fin r) E ℤ} (full : (over ℚ A).rank = r) :
    0 < (A * Aᵀ).det := by
  rw [← volumeSq_cast]
  exact_mod_cast volumeSq_pos full

/-- Base-two log-covolume per row. Only positive full row ranks enter the trials. -/
noncomputable def slope (A : Matrix (Fin r) E ℤ) : ℝ :=
  Real.log (volumeSq A) / (2 * (r : ℝ) * Real.log 2)

/-- An arbitrary constraint on the rows, for instance membership in a fixed lattice. -/
def slopes (P : ∀ r, Matrix (Fin r) E ℤ → Prop) : Set ℝ :=
  {x | ∃ (r : ℕ) (A : Matrix (Fin r) E ℤ), 0 < r ∧ (over ℚ A).rank = r ∧ P r A ∧ slope A = x}

theorem denominator_pos (hr : 0 < r) : 0 < 2 * (r : ℝ) * Real.log 2 :=
  mul_pos (mul_pos (by norm_num) (by exact_mod_cast hr)) (Real.log_pos (by norm_num))

theorem slope_mono {A B : Matrix (Fin r) E ℤ} (hr : 0 < r)
    (full : (over ℚ A).rank = r) (le : volumeSq A ≤ volumeSq B) : slope A ≤ slope B := by
  apply div_le_div_of_nonneg_right _ (denominator_pos hr).le
  exact Real.log_le_log (by exact_mod_cast volumeSq_pos full) (by exact_mod_cast le)

/-- Discreteness of squared volume gives a minimizer at each admissible rank. -/
theorem least_at_rank (P : Matrix (Fin r) E ℤ → Prop) (hr : 0 < r)
    (hex : ∃ A, (over ℚ A).rank = r ∧ P A) :
    ∃ A, (over ℚ A).rank = r ∧ P A ∧
      ∀ B, (over ℚ B).rank = r → P B → slope A ≤ slope B := by
  classical
  have ex : ∃ n : ℕ, ∃ A, (over ℚ A).rank = r ∧ P A ∧ volumeSq A = n := by
    obtain ⟨A,hf,hp⟩ := hex
    exact ⟨_,A,hf,hp,rfl⟩
  obtain ⟨A,hf,hp,ha⟩ := Nat.find_spec ex
  exact ⟨A,hf,hp,fun B hb hpb => slope_mono hr hf
    (ha.le.trans (Nat.find_min' ex ⟨B,hb,hpb,rfl⟩))⟩

/-- The first slope is attained. Neither the family of rows nor the set
of possible volumes is assumed finite. -/
theorem exists_isLeast (P : ∀ r, Matrix (Fin r) E ℤ → Prop) (hex : (slopes P).Nonempty) :
    ∃ x, IsLeast (slopes P) x := by
  let R : Set ℕ := {r | 0 < r ∧ ∃ A, (over ℚ A).rank = r ∧ P r A}
  have fin : R.Finite := by
    apply (Set.finite_Iic (Fintype.card E)).subset
    rintro r ⟨_,A,hf,_⟩
    exact hf.symm.le.trans (over ℚ A).rank_le_card_width
  have : Finite R := Set.finite_coe_iff.mpr fin
  choose A hf hp opt using fun r : R => least_at_rank (P r.val) r.property.1 r.property.2
  obtain ⟨_,s,B,hs,hb,pb,_⟩ := hex
  have ex : (Set.univ : Set R).Nonempty :=
    ⟨⟨s,hs,B,hb,pb⟩,Set.mem_univ _⟩
  obtain ⟨r,_,hmin⟩ := Set.exists_min_image _ (fun r : R => slope (A r)) (Set.finite_univ) ex
  refine ⟨slope (A r), ⟨r.val,A r,r.property.1,hf r,hp r,rfl⟩, ?_⟩
  rintro _ ⟨k,C,hk,hc,pc,rfl⟩
  let i : R := ⟨k,hk,C,hc,pc⟩
  exact (hmin i (Set.mem_univ _)).trans (opt i C hc pc)


end ForcedLatticeStages.Metric
