import ForcedLatticeStages.Counterexample
import ForcedLatticeStages.Extrema

/-!
# Numerical gaps in the four-line family

When p² ≥ 24q the optimum for each fixed configuration of directions is
attained after choosing the column scales. We compute both minima in
base-two log-covolume units, over the actual fiber and over its square.
-/

namespace ForcedLatticeStages

/-- Pair the projection of any fitting lattice with the section of any
other fitting lattice, allowing the two choices to agree. -/
def crossedGaps {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : Type*} [Sub D]
    (a : AddSubgroup X → D) (b : AddSubgroup Y → D) (t : Table X Y) : Set D :=
  {g | ∃ M N, Fits t M ∧ Fits t N ∧ b (projected N) - a (sectionAt M) = g}

namespace Example

open Averaging Harmonic FourLines MinorBounds ForcedLatticeStages.Metric

variable {q p r : ℕ} [Fact p.Prime] {x : Quad (ZMod p)} {u v : Blocks q → ZMod p}

/-- Convert a fourth power of a normalized volume to a base-two slope. -/
noncomputable def rate (w : ℕ) : ℝ := Real.log w / (4 * Real.log 2)

private theorem rate_mono {a b : ℕ} (ha : 0 < a) (le : a ≤ b) : rate a ≤ rate b := by
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)
  exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast le)

private theorem rate_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rate (a*b) = rate a + rate b := by
  unfold rate
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne'), add_div]

private theorem value_pos (hq : 0 < q) (x : Quad (ZMod p)) : 0 < value q x :=
  (Nat.mul_pos (by decide) (pow_pos hq 2)).trans_le (value_bounds q x).1

private theorem rate_pow (w : ℕ) (hr : 0 < r) :
    rate w = Real.log ((w : ℝ)^r) / ((r : ℝ) * (4 * Real.log 2)) := by
  rw [Real.log_pow, mul_div_mul_left _ _ (by exact_mod_cast hr.ne')]
  rfl

private theorem slope_pow {E : Type} [Fintype E] (A : Matrix (Fin r) E ℤ) :
    slope A = Real.log ((volumeSq A : ℝ)^2) / ((r : ℝ) * (4 * Real.log 2)) := by
  rw [Real.log_pow, Nat.cast_ofNat, show (r : ℝ) * (4 * Real.log 2) =
    2 * (2 * (r : ℝ) * Real.log 2) by ring, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

private theorem slope_of_trial [LinearOrder (Blocks q)]
    {A : Matrix (Fin r) (Blocks q) ℤ} (ha : Trial (Equiv.refl _) x u A)
    (hq : 0 < q) (hx : Distinct x) (large : 24*q ≤ p^2) :
    rate (value q x) ≤ slope A := by
  rw [rate_pow _ ha.pos, slope_pow, volumeSq_eq_minorSum]
  have hr : 0 < (r : ℝ) := by exact_mod_cast ha.pos
  have hw : 0 < (value q x : ℝ) := by exact_mod_cast value_pos hq x
  apply div_le_div_of_nonneg_right _
    (mul_pos hr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))).le
  exact Real.log_le_log (pow_pos hw _) (by exact_mod_cast ha.lower hq hx large)

private theorem trial_equality [LinearOrder (Blocks q)]
    {A : Matrix (Fin r) (Blocks q) ℤ} (ha : Trial (Equiv.refl _) x u A)
    (h : minorSum A ^ 2 = value q x ^ r) : slope A = rate (value q x) := by
  rw [rate_pow _ ha.pos, slope_pow, volumeSq_eq_minorSum,
    show (minorSum A : ℝ)^2 = (value q x : ℝ)^r by exact_mod_cast h]

/-- Every realization with these directions obeys both bounds. -/
theorem direction_bounds (hq : 0 < q) (hp : 5 ≤ p) (large : 24*q ≤ p^2)
    (hx : Distinct x) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    last p (sectionAt (lattice label other u v x)) ≤ Real.log p / Real.log 2 - rate (value q x) ∧
    rate (value q x.swap) ≤ Metric.first (projected (lattice label other u v x)) := by
  let f := Fintype.equivFin (Blocks q)
  let _ := LinearOrder.lift' f f.injective
  obtain ⟨hl,hr⟩ := spectra hq hp (realizes (two_ne hp) hx hu hv)
  constructor
  · apply sub_le_sub_left
    obtain ⟨r,A,hr,hf,hP,hA⟩ := (least hl).1
    rw [← hA]
    exact slope_of_trial ((left_rows hq hx hu hv).mp ⟨hr,hf,hP⟩) hq hx large
  · obtain ⟨r,A,hr,hf,hP,hA⟩ := (least hr).1
    rw [Metric.first,← hA]
    exact slope_of_trial ((right_rows hq hx hu hv).mp ⟨hr,hf,hP⟩) hq hx.swap large

/-- The two bounds for fixed directions are attained simultaneously, by
choosing the scales on the two sides independently. -/
theorem best_for_directions (hq : 0 < q) (hp : 5 ≤ p) (large : 24*q ≤ p^2) (hx : Distinct x) :
    ∃ (u v : Blocks q → ZMod p), (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧
      Fits (target p q) (lattice label other u v x) ∧
      last p (sectionAt (lattice label other u v x)) =
        Real.log p / Real.log 2 - rate (value q x) ∧
      Metric.first (projected (lattice label other u v x)) = rate (value q x.swap) := by
  let f := Fintype.equivFin (Blocks q)
  let _ := LinearOrder.lift' f f.injective
  obtain ⟨r,u,A,ha,va⟩ := attains (Equiv.refl _) hq hx
  obtain ⟨s,v,B,hb,vb⟩ := attains (Equiv.refl _) hq hx.swap
  have ok := realizes (two_ne hp) hx ha.units hb.units
  obtain ⟨low,high⟩ := direction_bounds hq hp large hx ha.units hb.units
  obtain ⟨hl,hr⟩ := spectra hq hp ok
  have a := (left_rows hq hx ha.units hb.units).mpr ha
  have b := (right_rows hq hx ha.units hb.units).mpr hb
  refine ⟨u,v,ha.units,hb.units,ok,le_antisymm low ?_,le_antisymm ?_ high⟩
  · apply sub_le_sub_left
    exact (least hl).2 ⟨r,A,a.1,a.2.1,a.2.2,trial_equality ha va⟩
  · exact (least hr).2 ⟨s,B,b.1,b.2.1,b.2.2,trial_equality hb vb⟩

private theorem combine (hq : 0 < q) {y : Quad (ZMod p)} {w : ℕ} (hw : 0 < w)
    (bound : w ≤ value q x * value q y) {a b : ℝ}
    (ha : a ≤ Real.log p / Real.log 2 - rate (value q x)) (hb : rate (value q y) ≤ b) :
    rate w - Real.log p / Real.log 2 ≤ b - a := by
  have sum := rate_mono hw bound
  rw [rate_mul (value_pos hq x) (value_pos hq y)] at sum
  linarith only [ha,hb,sum]

private theorem at_optimum (hq : 0 < q) {y : Quad (ZMod p)} {w : ℕ}
    (bound : w = value q x * value q y) {a b : ℝ}
    (ha : a = Real.log p / Real.log 2 - rate (value q x)) (hb : b = rate (value q y)) :
    b - a = rate w - Real.log p / Real.log 2 := by
  rw [bound, rate_mul (value_pos hq x) (value_pos hq y), ha, hb]
  ring

/-- Both coefficients come from actual lattices and give exact real
minima. The joint minimum uses a harmonic configuration on one side,
while the crossed minimum combines two different configurations. -/
theorem numerical_gaps (hq : 0 < q) (hp : 5 ≤ p) (large : 24*q ≤ p^2) :
    IsLeast (gaps (last p) Metric.first (target p q))
      (Real.log (1260*(q : ℝ)^4) / (4*Real.log 2) - Real.log p / Real.log 2) ∧
    IsLeast (crossedGaps (last p) Metric.first (target p q))
      (Real.log (1225*(q : ℝ)^4) / (4*Real.log 2) - Real.log p / Real.log 2) := by
  have two : (2 : ZMod p) ≠ 0 := two_ne hp
  have three : (3 : ZMod p) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide : 0 < 3) (by omega))
    simpa using this
  have hx := distinct_diagonal two
  obtain ⟨_,_,_,_,hm,ma,mb⟩ := best_for_directions hq hp large hx
  obtain ⟨_,_,_,_,hn,_,nb⟩ := best_for_directions hq hp large hx.swap
  rw [Quad.swap_swap] at nb
  have eq (w : ℕ) : rate (w*q^4) = Real.log (w*(q : ℝ)^4) / (4*Real.log 2) := by
    simp [rate]
  rw [← show rate (1260*q^4) = Real.log (1260*(q : ℝ)^4) / (4*Real.log 2) by
        simpa using eq 1260,
      ← show rate (1225*q^4) = Real.log (1225*(q : ℝ)^4) / (4*Real.log 2) by
        simpa using eq 1225]
  refine ⟨⟨⟨_,hm,at_optimum hq ?_ ma mb⟩,?_⟩,
    ⟨⟨_,_,hm,hn,at_optimum hq ?_ ma nb⟩,?_⟩⟩
  · rw [value_harmonic q harmonic_diagonal,
      value_other q (incompatible three hx harmonic_diagonal)]
    ring
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨u,v,x,hu,hv,hd,rfl⟩ := classified hq two hP
    obtain ⟨left,right⟩ := direction_bounds hq hp large hd hu hv
    exact combine hq (Nat.mul_pos (by decide) (pow_pos hq _)) (product three hd q) left right
  · rw [value_harmonic q harmonic_diagonal]
    ring
  · rintro _ ⟨P,Q,hP,hQ,rfl⟩
    obtain ⟨u,v,x,hu,hv,hd,rfl⟩ := classified hq two hP
    obtain ⟨s,t,y,hs,ht,he,rfl⟩ := classified hq two hQ
    have left := (direction_bounds hq hp large hd hu hv).1
    have right := (direction_bounds hq hp large he hs ht).2
    exact combine hq (Nat.mul_pos (by decide) (pow_pos hq _))
      ((show 1225*q^4 = 35*q^2 * (35*q^2) by ring).le.trans
        (Nat.mul_le_mul (value_bounds q x).1 (value_bounds q y.swap).1)) left right

/-- The gap gained from respecting the common directions is a strictly
positive constant, independent of both p and q in this regime. -/
theorem numerical_gap_difference (hq : 0 < q) (hp : 5 ≤ p) (large : 24*q ≤ p^2)
    {g c : ℝ} (hg : IsLeast (gaps (last p) Metric.first (target p q)) g)
    (hc : IsLeast (crossedGaps (last p) Metric.first (target p q)) c) :
    g - c = Real.log ((36 : ℝ) / 35) / (4*Real.log 2) ∧ c < g := by
  obtain ⟨joint,cross⟩ := numerical_gaps hq hp large
  have eq : g - c = Real.log ((36 : ℝ) / 35) / (4*Real.log 2) := by
    have nonzero : (q : ℝ)^4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
    rw [hg.unique joint, hc.unique cross, sub_sub_sub_cancel_right,
      ← sub_div, ← Real.log_div (mul_ne_zero (by norm_num) nonzero)
        (mul_ne_zero (by norm_num) nonzero), mul_div_mul_right _ _ nonzero]
    norm_num
  refine ⟨eq,sub_pos.mp ?_⟩
  rw [eq]
  exact div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

end Example
end ForcedLatticeStages
