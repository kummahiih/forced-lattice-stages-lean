import ForcedLatticeStages.FourLines
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting minors and excluding rank loss

An independent set of columns modulo p extends to a rational basis. Shortening
the row code counts how often it can be extended modulo p. Row elimination
then supplies a factor p for each dimension lost on reduction.

Theorem 6's minor estimate is `weighted_minors_of_lift`. The rank-loss bounds
are `factorial_rank_loss` for general codes and `four_line_rank_loss` for
Theorem 7. These use exact integer comparisons before taking roots and impose
no cutoff on the ordinary rank. The sum of squares is identified with the
Gram determinant in the CauchyBinet file.
-/

namespace ForcedLatticeStages.MinorBounds

open Finset

section Counting

variable {E : Type*} [DecidableEq E]

/-- Count incidences between two layers of sets. Each right set of size r has
at most r choose h left subsets of size h. -/
theorem incidence_bound {h r choices : ℕ} (left right : Finset (Finset E))
    (small : ∀ s ∈ left, s.card = h) (large : ∀ t ∈ right, t.card = r)
    (degree : ∀ s ∈ left, choices ≤ (right.filter (fun t => s ⊆ t)).card) :
    left.card * choices ≤ right.card * r.choose h := by
  calc
    left.card * choices = ∑ _s ∈ left, choices := by simp
    _ ≤ ∑ s ∈ left, (right.filter (fun t => s ⊆ t)).card := sum_le_sum degree
    _ = ∑ t ∈ right, (left.filter (fun s => s ⊆ t)).card := by
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ ∑ _t ∈ right, r.choose h := by
      apply sum_le_sum
      intro t ht
      rw [← large _ ht, ← card_powersetCard]
      exact card_le_card fun s hs => mem_powersetCard.mpr
        ⟨(mem_filter.mp hs).2, small _ (mem_filter.mp hs).1⟩
    _ = right.card * r.choose h := by simp

/-- Count independent sets by extending one column at a time. Here
`d (h - i)` bounds the number of extensions at step `i`. -/
theorem independent_count {h : ℕ} (I : ℕ → Finset (Finset E)) (d : ℕ → ℕ)
    (seed : ∅ ∈ I 0)
    (size : ∀ i ≤ h, ∀ s ∈ I i, s.card = i)
    (extend : ∀ i < h, ∀ s ∈ I i,
      d (h - i) ≤ ((I (i+1)).filter (fun t => s ⊆ t)).card) :
    ∏ i ∈ range h, d (h - i) ≤ h.factorial * (I h).card := by
  suffices ∀ j ≤ h, ∏ i ∈ range j, d (h - i) ≤ j.factorial * (I j).card from
    this h le_rfl
  intro j hj
  induction j with
  | zero => simpa using (card_pos.mpr ⟨∅,seed⟩ : 0 < (I 0).card)
  | succ i ih =>
    have step := incidence_bound (I i) (I (i+1)) (size i (by omega))
      (size _ hj) (extend i hj)
    rw [Nat.choose_succ_self_right] at step
    rw [prod_range_succ, Nat.factorial_succ]
    calc
      _ ≤ (i.factorial * (I i).card) * d (h-i) :=
        Nat.mul_le_mul_right _ (ih (by omega))
      _ = i.factorial * ((I i).card * d (h-i)) := by ring
      _ ≤ i.factorial * ((I (i+1)).card * (i+1)) := Nat.mul_le_mul_left _ step
      _ = _ := by ring

/-- The counting inequality in Theorem 6 with the denominator cleared.
The family `bases` lists the nonzero maximal minors. The divisibility and
column-extension inputs are stated explicitly. -/
theorem minor_bound {p r h : ℕ} (I : ℕ → Finset (Finset E))
    (d : ℕ → ℕ) (bases : Finset (Finset E)) (det : Finset E → ℤ)
    (seed : ∅ ∈ I 0)
    (size : ∀ i ≤ h, ∀ s ∈ I i, s.card = i)
    (extend : ∀ i < h, ∀ s ∈ I i,
      d (h - i) ≤ ((I (i+1)).filter (fun t => s ⊆ t)).card)
    (big : ∀ b ∈ bases, b.card = r)
    (completion : ∀ s ∈ I h, ∃ b ∈ bases, s ⊆ b)
    (ne : ∀ b ∈ bases, det b ≠ 0)
    (div : ∀ b ∈ bases, p^(r-h) ∣ (det b).natAbs) :
    p^(2*(r-h)) * (∏ i ∈ range h, d (h-i)) ≤
      r.descFactorial h * ∑ b ∈ bases, (det b).natAbs ^ 2 := by
  have complete : (I h).card ≤ bases.card * r.choose h := by
    refine (mul_one _).symm.le.trans (incidence_bound (I h) bases (size h le_rfl) big ?_)
    intro s hs
    obtain ⟨b,hb,hsb⟩ := completion _ hs
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hsb⟩⟩
  have sq : bases.card * p^(2*(r-h)) ≤ ∑ b ∈ bases, (det b).natAbs ^ 2 := by
    calc
      _ = ∑ _b ∈ bases, (p^(r-h))^2 := by rw [← pow_mul, Nat.mul_comm (r-h)]; simp
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        exact Nat.pow_le_pow_left (Nat.le_of_dvd (Int.natAbs_pos.mpr (ne _ hb)) (div _ hb)) _
  calc
    _ ≤ p^(2*(r-h)) * (h.factorial * (bases.card * r.choose h)) :=
      Nat.mul_le_mul_left _ ((independent_count _ _ seed size extend).trans
        (Nat.mul_le_mul_left _ complete))
    _ = r.descFactorial h * (bases.card * p^(2*(r-h))) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ sq

end Counting

/-- The factor by which the clearing denominator can grow in one rank step. -/
theorem desc_step {r h : ℕ} (rank : h ≤ r) :
    (r+1).descFactorial h ≤ (h+1) * r.descFactorial h := by
  have pos : 0 < r + 1 - h := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.succ_descFactorial, ← mul_assoc]
  apply Nat.mul_le_mul_right
  have scalar := Nat.mul_le_mul_left h pos
  nlinarith [Nat.sub_add_cancel (show h ≤ r+1 by omega)]

/-- Propagate a bound at the first possible lost rank to *all* higher
ranks. A denominator `A` allows the threshold `D/A` to be fractional. -/
theorem propagate {p h V2 W r A D : ℕ} (rank : h < r)
    (base : (h+1).factorial * D^(h+1) ≤ p^2 * A^(h+1) * W)
    (growth : (h+1) * D ≤ p^2 * A)
    (bound : p^(2*(r-h)) * W ≤ r.descFactorial h * V2) :
    D^r ≤ A^r * V2 := by
  have aux : ∀ i ≥ h+1, i.descFactorial h * D^i ≤ p^(2*(i-h)) * A^i * W := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      rw [show h+1-h = 1 by omega, mul_one]
      have eq : (h+1).descFactorial h = (h+1).factorial := by
        rw [← Nat.descFactorial_self (h+1), Nat.descFactorial_succ (h+1) h,
          show h+1-h = 1 by omega, one_mul]
      rwa [eq]
    | succ i hi ih =>
      have step := Nat.mul_le_mul (desc_step (show h ≤ i by omega)) (le_refl (D^i * D))
      rw [pow_succ D, pow_succ A, show 2 * (i+1-h) = 2*(i-h)+2 by omega, pow_add]
      refine step.trans ?_
      calc
        _ = (i.descFactorial h * D^i) * ((h+1) * D) := by ring
        _ ≤ (p^(2*(i-h)) * A^i * W) * (p^2 * A) := Nat.mul_le_mul ih growth
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.descFactorial_pos.mpr rank.le)
  calc
    _ ≤ _ := aux r rank
    _ = A^r * (p^(2*(r-h)) * W) := by ring
    _ ≤ A^r * (r.descFactorial h * V2) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

/-- Product of generalized weights in Section 9 for h = 0,1,2. -/
def weights (q h : ℕ) : ℕ :=
  if h = 0 then 1 else if h = 1 then 6*q else 9*q * (6*q)

/-- Both size regimes in the four-line family. In the small-prime
regime this gives the lower threshold p/2 on normalized row volume. -/
theorem scaled_rank_loss {p q r h V2 D : ℕ} (rank : h < r) (dim : h ≤ 2)
    (small : D ≤ 24*q) (prime : D ≤ p^2)
    (bound : p^(2*(r-h)) * weights q h ≤ r.descFactorial h * V2) :
    D^r ≤ 4^r * V2 := by
  apply propagate rank _ _ bound
  · rcases (show h = 0 ∨ h = 1 ∨ h = 2 by omega) with rfl | rfl | rfl
    · norm_num [weights, Nat.factorial]
      nlinarith
    · norm_num [weights, Nat.factorial]
      nlinarith [Nat.mul_le_mul prime small]
    · norm_num [weights, Nat.factorial]
      nlinarith [Nat.mul_le_mul prime (Nat.pow_le_pow_left small 2)]
  · exact (Nat.mul_le_mul (show h + 1 ≤ 4 by omega) prime).trans_eq (mul_comm _ _)

/-- Theorem 7 needs no cutoff on the ordinary rank `r`. -/
theorem rank_loss {p q r h V2 : ℕ} (rank : h < r) (dim : h ≤ 2)
    (large : 24*q ≤ p^2)
    (bound : p^(2*(r-h)) * weights q h ≤ r.descFactorial h * V2) :
    (6*q)^r ≤ V2 := by
  have key := scaled_rank_loss rank dim le_rfl large bound
  rw [show 24*q = 4*(6*q) by ring, mul_pow] at key
  exact Nat.le_of_mul_le_mul_left key (Nat.pow_pos (by decide))

section Divisibility

open Matrix

/-- Eliminate each row in s using only rows in the disjoint set b.
Each elimination supplies one factor p to the determinant. -/
theorem dvd_det_of_decomposition {N : Type*} [Fintype N] [DecidableEq N]
    (p : ℤ) (A : Matrix N N ℤ) (b s : Finset N) (disj : Disjoint s b)
    (decomp : ∀ i ∈ s, ∃ (v : N → ℤ) (c : N → ℤ),
      A i = p • v + ∑ j ∈ b, c j • A j) :
    p^s.card ∣ A.det := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i s hi ih =>
    rw [disjoint_insert_left] at disj
    obtain ⟨v,c,eq⟩ := decomp i (mem_insert_self _ _)
    have det_eq : A.det = p * (A.updateRow i v).det := by
      have aux := det_updateRow_sum_aux (A.updateRow i v) (j := i) b disj.1 c p
      have fixed : ∑ j ∈ b, c j • A.updateRow i v j = ∑ j ∈ b, c j • A j := by
        apply sum_congr rfl
        intro j hj
        have hji : j ≠ i := ne_of_mem_of_not_mem hj disj.1
        simp [hji]
      have undo : (A.updateRow i v).updateRow i (A i) = A := by
        ext j k
        by_cases h : j = i <;> simp [h]
      rw [fixed, updateRow_self, ← eq, undo] at aux
      exact aux
    have still : ∀ j ∈ s, ∃ (w : N → ℤ) (a : N → ℤ),
        A.updateRow i v j = p • w + ∑ k ∈ b, a k • A.updateRow i v k := by
      intro j hj
      obtain ⟨w,a,hw⟩ := decomp j (mem_insert_of_mem hj)
      refine ⟨w,a,?_⟩
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      have fixed : ∑ k ∈ b, a k • A.updateRow i v k = ∑ k ∈ b, a k • A k := by
        apply sum_congr rfl
        intro k hk
        have hki : k ≠ i := ne_of_mem_of_not_mem hk disj.1
        simp [hki]
      rw [fixed]
      simpa [hji] using hw
    rw [card_insert_of_notMem hi, pow_succ', det_eq]
    exact mul_dvd_mul_left p (ih _ disj.2 still)

/-- A spanning witness for the row space modulo p. -/
def RowSpan {E N : Type*} (p : ℕ) (X : Matrix N E ℤ) (b : Finset N) : Prop :=
  ∀ i, ∃ c : N → ZMod p, ∀ e, (X i e : ZMod p) = ∑ j ∈ b, c j * (X j e : ZMod p)

/-- A modular row spanning set bounds divisibility of every maximal minor.
Repeated column indices are allowed. -/
theorem dvd_maximal_minor {N E : Type*} [Fintype N] [DecidableEq N]
    {p : ℕ} [NeZero p] {X : Matrix N E ℤ} {b : Finset N} (span : RowSpan p X b)
    (col : N → E) :
    p^(Fintype.card N - b.card) ∣ (X.submatrix id col).det.natAbs := by
  let A := X.submatrix id col
  have disj : Disjoint (univ \ b) b := by
    exact disjoint_left.mpr fun _ hj => (mem_sdiff.mp hj).2
  have decomp : ∀ i ∈ univ \ b, ∃ (v : N → ℤ) (a : N → ℤ),
      A i = (p : ℤ) • v + ∑ j ∈ b, a j • A j := by
    intro i _
    obtain ⟨c,hc⟩ := span i
    let a : N → ℤ := fun j => (c j).val
    have div : ∀ k, (p : ℤ) ∣ A i k - ∑ j ∈ b, a j * A j k := by
      intro k
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_sum]
      simpa only [A, Matrix.submatrix_apply, id_eq, a, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val] using hc (col k)
    choose v hv using div
    refine ⟨v,a,?_⟩
    funext k
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sub_eq_iff_eq_add.mp (hv k)
  have div := Int.natAbs_dvd_natAbs.mpr (dvd_det_of_decomposition _ _ _ _ disj decomp)
  simpa only [Int.natAbs_pow, Int.natAbs_natCast, card_sdiff_of_subset (subset_univ _),
    card_univ] using div

end Divisibility

/-- The generalized weights used for the four-line code. -/
def fourWeight (q j : ℕ) : ℕ := if j = 1 then 6*q else 9*q

theorem product_weights {q h : ℕ} (dim : h ≤ 2) :
    ∏ i ∈ range h, fourWeight q (h-i) = weights q h := by
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [fourWeight, weights, prod_range_succ]

section Maximal

variable {E : Type*} [LinearOrder E] [Fintype E] {r : ℕ}

/-- The maximal minor using the increasing enumeration of the column set. -/
noncomputable def minor (X : Matrix (Fin r) E ℤ) (s : Finset E) : ℤ :=
  if hs : s.card = r then (X.submatrix id (s.orderEmbOfFin hs)).det else 0

/-- The nonzero terms of the squared minor expansion. -/
noncomputable def nonzeroBases (X : Matrix (Fin r) E ℤ) : Finset (Finset E) :=
  (univ.powersetCard r).filter (fun s => minor X s ≠ 0)

/-- Sum of squares in the Cauchy--Binet expansion, computed in naturals. -/
noncomputable def minorSum (X : Matrix (Fin r) E ℤ) : ℕ :=
  ∑ s ∈ nonzeroBases X, (minor X s).natAbs ^ 2

end Maximal

section Selection

/-- Extend an independent set of labels to a basis of a finite family. -/
theorem span_selection {E K V : Type*} [Fintype E] [Field K] [AddCommGroup V] [Module K V]
    {v : E → V} {s : Finset E} (ind : LinearIndepOn K v (s : Set E)) :
    ∃ b : Finset E, s ⊆ b ∧ b.card = Module.finrank K (Submodule.span K (Set.range v)) ∧
      LinearIndepOn K v (b : Set E) ∧
      ∀ i, v i ∈ Submodule.span K (v '' (b : Set E)) := by
  classical
  let t := ind.extend (Set.subset_univ _)
  have incl : (s : Set E) ⊆ t := ind.subset_extend _
  have indep : LinearIndepOn K v t := ind.linearIndepOn_extend _
  have span : Submodule.span K (v '' t) = Submodule.span K (Set.range v) := by
    simpa only [Set.image_univ] using ind.span_image_extend_eq_span_image (Set.subset_univ _)
  refine ⟨t.toFinset, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact Set.mem_toFinset.mpr (incl hx)
  · rw [Set.toFinset_card, ← span, ← Set.range_domRestrict v t]
    exact linearIndependent_iff_card_eq_finrank_span.mp indep.linearIndependent
  · simpa only [Set.coe_toFinset] using indep
  · intro i
    rw [Set.coe_toFinset, span]
    exact Submodule.subset_span ⟨i,rfl⟩

/-- Change the coefficient ring of an integer matrix. -/
noncomputable def over (K : Type*) [CommRing K] {N E : Type*} (X : Matrix N E ℤ) : Matrix N E K :=
  X.map (Int.castRingHom K)

/-- Spanning rows exist for the actual rank modulo p. -/
theorem modular_row_span {p : ℕ} [Fact p.Prime] {E N : Type*} [Fintype N] [Fintype E]
    (X : Matrix N E ℤ) :
    ∃ b : Finset N, b.card = (over (ZMod p) X).rank ∧ RowSpan p X b := by
  let R := over (ZMod p) X
  have empty : LinearIndepOn (ZMod p) R.row ((∅ : Finset N) : Set N) := by simp
  obtain ⟨b,_,card,_,gen⟩ := span_selection (K := ZMod p) (v := R.row) (s := ∅) empty
  refine ⟨b,card.trans R.rank_eq_finrank_span_row.symm,?_⟩
  intro i
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (ZMod p)).mp (gen i)
  refine ⟨c,fun e => ?_⟩
  have eq := congrFun hc.symm e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eq
  exact eq

/-- Independence after reduction implies rational independence, by selecting
a square submatrix of independent rows and transporting its nonzero determinant. -/
theorem lift_independent {p : ℕ} [Fact p.Prime] {N E : Type*} [Fintype N] [Fintype E]
    {X : Matrix N E ℤ} (ind : LinearIndependent (ZMod p) (over (ZMod p) X).col) :
    LinearIndependent ℚ (over ℚ X).col := by
  classical
  let R := over (ZMod p) X
  have eq : Fintype.card E = R.rank := by
    rw [R.rank_eq_finrank_span_cols]
    exact linearIndependent_iff_card_eq_finrank_span.mp ind
  have empty : LinearIndepOn (ZMod p) R.row ((∅ : Finset N) : Set N) := by simp
  obtain ⟨b,_,card,rows,_⟩ := span_selection (K := ZMod p) (v := R.row) (s := ∅) empty
  have eqb : Fintype.card E = Fintype.card b := by
    rw [Fintype.card_coe, card, ← R.rank_eq_finrank_span_row, eq]
  let e := Fintype.equivOfCardEq eqb
  let f : E → N := fun i => (e i).val
  let A := X.submatrix f id
  have independent : LinearIndependent (ZMod p) (over (ZMod p) A).row :=
    rows.linearIndependent.comp e e.injective
  have unit := Matrix.linearIndependent_row_iff_isUnit.mp independent
  have det : A.det ≠ 0 := by
    intro hz
    have nonzero := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
    apply nonzero
    change ((Int.castRingHom (ZMod p)).mapMatrix A).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  have overQ : (over ℚ A).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    change (A.det : ℚ) ≠ 0
    exact_mod_cast det
  have full : (over ℚ A).rank = Fintype.card E :=
    (Matrix.linearIndependent_rows_of_det_ne_zero overQ).rank_matrix
  have le : (over ℚ A).rank ≤ (over ℚ X).rank := (over ℚ X).rank_submatrix_le f id
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Set.finrank, ← Matrix.rank_eq_finrank_span_cols]
  exact le_antisymm (full.symm.le.trans le) (over ℚ X).rank_le_card_width

/-- Every independent set of columns modulo p extends to one of the
nonzero terms in the maximal-minor expansion. -/
theorem complete_minor {p : ℕ} [Fact p.Prime] {E : Type*} [LinearOrder E] [Fintype E]
    {r : ℕ} {X : Matrix (Fin r) E ℤ} (full : (over ℚ X).rank = r)
    {s : Finset E} (ind : LinearIndepOn (ZMod p) (over (ZMod p) X).col (s : Set E)) :
    ∃ t ∈ nonzeroBases X, s ⊆ t := by
  have lifted : LinearIndepOn ℚ (over ℚ X).col (s : Set E) :=
    lift_independent (p := p) (X := X.submatrix id (fun e : s => e.val)) ind.linearIndependent
  obtain ⟨t,inc,card,li,_⟩ := span_selection lifted
  rw [← Matrix.rank_eq_finrank_span_cols,full] at card
  refine ⟨t, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card⟩,?_⟩, inc⟩
  let f : Fin r → t := fun i => ⟨t.orderEmbOfFin card i, t.orderEmbOfFin_mem card i⟩
  have inj : Function.Injective f := by
    intro i j hij
    exact (t.orderEmbOfFin card).injective (congrArg Subtype.val hij)
  let A := X.submatrix id (t.orderEmbOfFin card)
  have independent : LinearIndependent ℚ (over ℚ A).col :=
    li.linearIndependent.comp f inj
  have unit := Matrix.linearIndependent_col_iff_isUnit.mp independent
  have nonzero := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  rw [minor, dite_eq_left card]
  change A.det ≠ 0
  intro hz
  apply nonzero
  change ((Int.castRingHom ℚ).mapMatrix A).det = 0
  rw [← RingHom.map_det, hz, map_zero]

end Selection

section Codes

variable {K N E : Type*} [Field K]

/-- Row code of a matrix. -/
noncomputable def words (A : Matrix N E K) : Submodule K (E → K) :=
  Submodule.span K (Set.range A.row)

variable [Fintype E]

open scoped Classical in
/-- Support of a subcode, the union of the supports of its words. -/
noncomputable def support (V : Submodule K (E → K)) : Finset E :=
  univ.filter (fun x => ∃ c ∈ V, c x ≠ 0)

theorem mem_support {V : Submodule K (E → K)} {x : E} :
    x ∈ support V ↔ ∃ c ∈ V, c x ≠ 0 := by
  classical
  simp [support]

/-- Lower bounds on generalized Hamming weights. A subcode of dimension
at least j must use at least d j labels. -/
def WeightBound (W : Submodule K (E → K)) (d : ℕ → ℕ) : Prop :=
  ∀ j, 0 < j → ∀ V : Submodule K (E → K), V ≤ W →
    j ≤ Module.finrank K V → d j ≤ (support V).card

omit [Fintype E] in
/-- A column relation is valid on every word of the row code. -/
theorem column_relation {A : Matrix N E K} {s : Finset E} {x : E}
    (dep : A.col x ∈ Submodule.span K (A.col '' (s : Set E))) :
    ∃ a : E → K, ∀ w ∈ words A, w x = ∑ i ∈ s, a i * w i := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp dep
  refine ⟨a,?_⟩
  intro w hw
  change w ∈ Submodule.span K (Set.range A.row) at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    have he := congrFun ha.symm i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    exact he
  | zero => simp
  | add y z _ _ hy hz => simp only [Pi.add_apply,hy,hz,mul_add,sum_add_distrib]
  | smul b y _ hy =>
    simp only [Pi.smul_apply,smul_eq_mul,hy,mul_sum]
    apply sum_congr rfl
    intro i _
    ring

variable [Fintype N]

/-- Shortening on s costs at most s.card dimensions, and every position
in the shortened support gives a column outside the span of s. -/
theorem shortened (A : Matrix N E K) (s : Finset E) :
    ∃ V : Submodule K (E → K), V ≤ words A ∧ A.rank - s.card ≤ Module.finrank K V ∧
      ∀ x ∈ support V, A.col x ∉ Submodule.span K (A.col '' (s : Set E)) := by
  classical
  let f := (LinearMap.funLeft K K (fun x : s => (x.val : E))).domRestrict (words A)
  let V := f.ker.map (words A).subtype
  have inc : V ≤ words A := Submodule.map_subtype_le _ _
  refine ⟨V,inc,?_,?_⟩
  · rw [A.rank_eq_finrank_span_row]
    change Module.finrank K (words A) - s.card ≤ Module.finrank K (f.ker.map (words A).subtype)
    rw [Submodule.finrank_map_subtype_eq]
    have e := f.finrank_range_add_finrank_ker
    have le := f.range.finrank_le
    rw [Module.finrank_pi, Fintype.card_coe] at le
    omega
  · intro x hx dep
    obtain ⟨w,hw,hn⟩ := mem_support.mp hx
    obtain ⟨a,ha⟩ := column_relation dep
    apply hn
    rw [ha w (inc hw)]
    apply sum_eq_zero
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hw
    have z : ((words A).subtype y) i = 0 := congrFun (LinearMap.mem_ker.mp hy) ⟨i,hi⟩
    rw [z,mul_zero]

end Codes

section Growth

variable {K N E : Type*} [Field K] [Fintype N] [Fintype E]

open scoped Classical in
/-- The layer of independent column sets of size i. -/
noncomputable def layer (A : Matrix N E K) (i : ℕ) : Finset (Finset E) :=
  (univ.powersetCard i).filter (fun s => LinearIndepOn K A.col (s : Set E))

omit [Fintype N] in
theorem mem_layer {A : Matrix N E K} {s : Finset E} {i : ℕ} :
    s ∈ layer A i ↔ s.card = i ∧ LinearIndepOn K A.col (s : Set E) := by
  classical
  simp [layer,mem_powersetCard]

theorem layer_growth [DecidableEq E] {A : Matrix N E K} {d : ℕ → ℕ}
    (wt : WeightBound (words A) d) (i : ℕ) (hi : i < A.rank)
    (s : Finset E) (hs : s ∈ layer A i) :
    d (A.rank - i) ≤ ((layer A (i+1)).filter (fun t => s ⊆ t)).card := by
  obtain ⟨size,ind⟩ := mem_layer.mp hs
  obtain ⟨V,inc,lb,good⟩ := shortened A s
  rw [size] at lb
  refine (wt _ (by omega) _ inc lb).trans ?_
  have avoid : ∀ x ∈ support V, x ∉ s := fun x hx hxs =>
    good x hx (Submodule.subset_span (Set.mem_image_of_mem _ hxs))
  apply card_le_card_of_injOn (fun x => insert x s)
  · intro x hx
    refine mem_filter.mpr ⟨mem_layer.mpr ⟨?_,?_⟩,subset_insert _ _⟩
    · rw [card_insert_of_notMem (avoid x hx),size]
    · rw [coe_insert]
      exact ind.insert (good _ hx)
  · intro x hx y _ hxy
    have memi : x ∈ insert y s := by
      rw [← show insert x s = insert y s from hxy]
      exact mem_insert_self _ _
    exact (mem_insert.mp memi).resolve_right (avoid x hx)

end Growth

section MatrixBound

variable {E : Type*} [LinearOrder E] [Fintype E] {p r : ℕ} [Fact p.Prime]

/-- First inequality of Theorem 6 for an arbitrary integral matrix of full
row rank. The product uses generalized support lower bounds on its reduction
modulo p. The denominator r!/(r-h)! has been cleared. -/
theorem weighted_minors (X : Matrix (Fin r) E ℤ) (full : (over ℚ X).rank = r)
    {d : ℕ → ℕ} (wt : WeightBound (words (over (ZMod p) X)) d) :
    let h := (over (ZMod p) X).rank
    p^(2*(r-h)) * (∏ i ∈ range h, d (h-i)) ≤ r.descFactorial h * minorSum X := by
  obtain ⟨b,hb,span⟩ := modular_row_span (p := p) X
  dsimp only
  unfold minorSum
  refine minor_bound (layer (over (ZMod p) X)) d _ _
    (mem_layer.mpr (by simp)) (fun _ _ _ hs => (mem_layer.mp hs).1)
    (layer_growth wt) ?_ ?_ (fun _ hs => (mem_filter.mp hs).2) ?_
  · exact fun _ hs => (mem_powersetCard.mp (mem_filter.mp hs).1).2
  · exact fun _ hs => complete_minor full (mem_layer.mp hs).2
  · intro s hs
    have size : s.card = r := (mem_powersetCard.mp (mem_filter.mp hs).1).2
    rw [minor, dite_eq_left size]
    simpa only [Fintype.card_fin, hb] using dvd_maximal_minor span (s.orderEmbOfFin size)

end MatrixBound

section Plane

open Harmonic FourLines

variable {K : Type} [Field K] {E : Type*}

/-- Evaluation of one linear functional on the scaled projective columns. -/
def evaluate (x : Quad K) (color : E → Fin 4) (m : E → K) : (K × K) →ₗ[K] (E → K) where
  toFun z e := m e * (z.1 * (point x (color e)).1 + z.2 * (point x (color e)).2)
  map_add' a b := by
    funext e
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]
    ring
  map_smul' c a := by
    funext e
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

private theorem zero_on_pair {x y z : K × K} (hd : det x y ≠ 0)
    (hx : z.1 * x.1 + z.2 * x.2 = 0)
    (hy : z.1 * y.1 + z.2 * y.2 = 0) : z = 0 := by
  apply Prod.ext
  · have eq : z.1 * det x y =
        (z.1 * x.1 + z.2 * x.2) * y.2 - (z.1 * y.1 + z.2 * y.2) * x.2 := by
      unfold det
      ring
    rw [hx,hy,zero_mul,zero_mul,sub_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right hd
  · have eq : z.2 * det x y =
        (z.1 * y.1 + z.2 * y.2) * x.1 - (z.1 * x.1 + z.2 * x.2) * y.1 := by
      unfold det
      ring
    rw [hx,hy,zero_mul,zero_mul,sub_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right hd

variable [Fintype E] {x : Quad K} {color : E → Fin 4} {m : E → K}

omit [Fintype E] in
/-- Evaluation has rank at most two, regardless of the number of labels. -/
theorem evaluate_rank (x : Quad K) (color : E → Fin 4) (m : E → K) :
    Module.finrank K (evaluate x color m).range ≤ 2 := by
  simpa [Module.finrank_prod] using (evaluate x color m).finrank_range_le

/-- The two-dimensional evaluation code has no unused coordinates. -/
theorem support_evaluate (hx : Distinct x) (hm : ∀ e, m e ≠ 0) :
    support (evaluate x color m).range = univ := by
  apply eq_univ_of_forall
  intro e
  rw [mem_support]
  by_contra! h
  have a := h _ (LinearMap.mem_range_self (evaluate x color m) (1,0))
  have b := h _ (LinearMap.mem_range_self (evaluate x color m) (0,1))
  simp [evaluate,hm e] at a b
  obtain ⟨j,hj⟩ := exists_ne (color e)
  exact det_ne hx (Ne.symm hj) (by simp [det,a,b])

/-- The generalized weights 6q and 9q hold uniformly under all nonzero
column scalings and for every linear subcode of the evaluation code. -/
theorem four_weights {q : ℕ} (hx : Distinct x) (hm : ∀ e, m e ≠ 0)
    (count : 9*q ≤ Fintype.card E)
    (freq : ∀ c, (univ.filter fun e => color e = c).card ≤ 3*q) :
    WeightBound (evaluate x color m).range (fourWeight q) := by
  intro j hj V inc dim
  unfold fourWeight
  split
  · have ex : ∃ w ∈ V, w ≠ 0 := by
      by_contra! h
      have bot : V = ⊥ := eq_bot_iff.mpr (fun w hw => by simp [h w hw])
      rw [bot, finrank_bot] at dim
      omega
    obtain ⟨w,hw,hn⟩ := ex
    obtain ⟨z,rfl⟩ := inc hw
    by_cases hz : ∃ e, evaluate x color m z e = 0
    · obtain ⟨e,he⟩ := hz
      have size := card_filter_add_card_filter_not (s := (univ : Finset E))
        (fun i => color i = color e)
      rw [card_univ] at size
      have upper := freq (color e)
      have lb : 6*q ≤ (univ.filter fun i => ¬color i = color e).card := by omega
      refine lb.trans (card_le_card ?_)
      intro i hi
      refine mem_support.mpr ⟨_,hw,?_⟩
      intro hi0
      have z0 := zero_on_pair (z := z) (det_ne hx (mem_filter.mp hi).2)
        ((mul_eq_zero.mp hi0).resolve_left (hm i))
        ((mul_eq_zero.mp he).resolve_left (hm e))
      exact hn (z0 ▸ map_zero _)
    · push Not at hz
      have all : support V = univ := eq_univ_of_forall
        (fun i => mem_support.mpr ⟨_,hw,hz i⟩)
      rw [all,card_univ]
      omega
  · have eq := Submodule.eq_of_le_of_finrank_le inc
      ((evaluate_rank x color m).trans ((show 2 ≤ j by omega).trans dim))
    rw [eq, support_evaluate hx hm, card_univ]
    exact count

end Plane

section FourLineMatrix

open Harmonic FourLines

variable {E : Type*} [LinearOrder E] [Fintype E] {p q r : ℕ} [Fact p.Prime]

omit [LinearOrder E] [Fintype E] in
/-- Pointwise row data suffice for containment in the scaled evaluation code. -/
theorem code_of_rows (X : Matrix (Fin r) E ℤ) (x : Quad (ZMod p))
    (color : E → Fin 4) (m : E → ZMod p) (u v : Fin r → ZMod p)
    (hX : ∀ i e, (X i e : ZMod p) =
      m e * (u i * (point x (color e)).1 + v i * (point x (color e)).2)) :
    words (over (ZMod p) X) ≤ (evaluate x color m).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨(u i,v i),funext (fun e => (hX i e).symm)⟩

omit [LinearOrder E] in
/-- Any subcode of the evaluation code has dimension at most two. -/
theorem rank_le_two_of_code {K : Type} {N : Type*} [Field K] [Fintype N]
    {A : Matrix N E K} {x : Quad K} {color : E → Fin 4} {m : E → K}
    (code : words A ≤ (evaluate x color m).range) : A.rank ≤ 2 := by
  rw [A.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono code).trans (evaluate_rank _ _ _)

/-- Every matrix with the specified reduction has row rank at most two
modulo p and satisfies the weighted determinant inequality at its actual
modular rank. The rows can have arbitrary independent integral lifts. -/
theorem four_line_matrix (X : Matrix (Fin r) E ℤ) (x : Quad (ZMod p))
    (color : E → Fin 4) (m : E → ZMod p)
    (hx : Distinct x) (hm : ∀ e, m e ≠ 0) (count : 9*q ≤ Fintype.card E)
    (freq : ∀ c, (univ.filter fun e => color e = c).card ≤ 3*q)
    (code : words (over (ZMod p) X) ≤ (evaluate x color m).range)
    (full : (over ℚ X).rank = r) :
    let h := (over (ZMod p) X).rank
    h ≤ 2 ∧ p^(2*(r-h)) * weights q h ≤ r.descFactorial h * minorSum X := by
  let A := over (ZMod p) X
  have dim := rank_le_two_of_code code
  have wt : WeightBound (words A) (fourWeight q) :=
    fun j hj V hV => four_weights hx hm count freq j hj V (hV.trans code)
  exact ⟨dim, by rw [← product_weights dim]; exact weighted_minors X full wt⟩

/-- All rank-loss cases of Theorem 7, with no bound on r. -/
theorem four_line_rank_loss (X : Matrix (Fin r) E ℤ) (x : Quad (ZMod p))
    (color : E → Fin 4) (m : E → ZMod p)
    (hx : Distinct x) (hm : ∀ e, m e ≠ 0) (count : 9*q ≤ Fintype.card E)
    (freq : ∀ c, (univ.filter fun e => color e = c).card ≤ 3*q)
    (code : words (over (ZMod p) X) ≤ (evaluate x color m).range)
    (full : (over ℚ X).rank = r) (loss : (over (ZMod p) X).rank < r)
    (large : 24*q ≤ p^2) : (6*q)^r ≤ minorSum X := by
  obtain ⟨dim,bound⟩ := four_line_matrix X x color m hx hm count freq code full
  exact rank_loss loss dim large bound

end FourLineMatrix

section Scaling

variable {K E : Type*} [Field K] [Fintype E] {C : Submodule K (E → K)} {d : ℕ → ℕ}

/-- The exact-dimensional definition of generalized Hamming weight gives
the same bounds as the version for dimensions at least j. -/
theorem weightBound_iff : WeightBound C d ↔
    ∀ j, 0 < j → ∀ V : Submodule K (E → K), V ≤ C →
      j = Module.finrank K V → d j ≤ (support V).card := by
  refine ⟨fun h j hj V hV hv => h j hj V hV hv.le, ?_⟩
  intro h j hj V hV dim
  let v : Fin j → V := (Module.finBasis K V) ∘ (Fin.castLEEmb dim)
  have ind : LinearIndependent K v :=
    (Module.finBasis K V).linearIndependent.comp _ (Fin.castLEEmb dim).injective
  let U := (Submodule.span K (Set.range v)).map V.subtype
  have inc : U ≤ V := Submodule.map_subtype_le _ _
  have rank : j = Module.finrank K U := by
    unfold U
    rw [Submodule.finrank_map_subtype_eq]
    simpa only [Fintype.card_fin, Set.finrank] using
      (linearIndependent_iff_card_eq_finrank_span.mp ind)
  refine (h j hj U (inc.trans hV) rank).trans (card_le_card ?_)
  intro x hx
  obtain ⟨w,hw,hn⟩ := mem_support.mp hx
  exact mem_support.mpr ⟨w,inc hw,hn⟩

/-- Coordinatewise multiplication by a vector of scalars. -/
def scale (m : E → K) : (E → K) →ₗ[K] (E → K) where
  toFun w i := m i * w i
  map_add' a b := by ext; simp [mul_add]
  map_smul' c w := by ext; simp [mul_left_comm]

omit [Fintype E] in
theorem unscale {m : E → K} (hm : ∀ i, m i ≠ 0) (w : E → K) :
    scale m⁻¹ (scale m w) = w := by
  funext i
  exact inv_mul_cancel_left₀ (hm i) (w i)

/-- Coordinatewise scaling by units preserves all support bounds. -/
theorem WeightBound.scaled (wt : WeightBound C d) {m : E → K} (hm : ∀ i, m i ≠ 0) :
    WeightBound (C.map (scale m)) d := by
  intro j hj V inc dim
  let U := V.map (scale m⁻¹)
  have sub : U ≤ C := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨u,hu,rfl⟩ := inc hw
    rwa [unscale hm]
  have lift : V ≤ U.map (scale m) := by
    intro w hw
    refine ⟨_,⟨w,hw,rfl⟩,?_⟩
    funext i
    exact mul_inv_cancel_left₀ (hm i) (w i)
  have size := (dim.trans (Submodule.finrank_mono lift)).trans (Submodule.finrank_map_le _ _)
  refine (wt j hj U sub size).trans (card_le_card ?_)
  intro i hi
  obtain ⟨_,⟨w,hw,rfl⟩,ne⟩ := mem_support.mp hi
  exact mem_support.mpr ⟨w,hw, fun eq => ne (by simp [scale,eq])⟩

/-- A lower bound for the weight of each nonzero word also bounds every
positive-dimensional subcode. -/
theorem weightBound_of_minimum [DecidableEq K] {D : ℕ}
    (wt : ∀ w ∈ C, w ≠ 0 → D ≤ (univ.filter fun i => w i ≠ 0).card) :
    WeightBound C (fun _ => D) := by
  intro j hj V inc dim
  have ex : ∃ w ∈ V, w ≠ 0 := by
    by_contra! h
    have bot : V = ⊥ := eq_bot_iff.mpr (fun w hw => by simp [h w hw])
    rw [bot, finrank_bot] at dim
    omega
  obtain ⟨w,hw,hn⟩ := ex
  exact (wt w (inc hw) hn).trans (card_le_card fun i hi =>
    mem_support.mpr ⟨w,hw,(mem_filter.mp hi).2⟩)

end Scaling

section GeneralMatrix

variable {E : Type*} [LinearOrder E] [Fintype E] {p r : ℕ} [Fact p.Prime]

/-- Theorem 6, first inequality, for an arbitrary code C, arbitrary nonzero
column scalings and arbitrary integral lifts of linearly independent rows
over the rationals. A linear dependence modulo p is allowed. -/
theorem weighted_minors_of_lift (X : Matrix (Fin r) E ℤ)
    (C : Submodule (ZMod p) (E → ZMod p)) (m : E → ZMod p) (hm : ∀ i, m i ≠ 0)
    (code : words (over (ZMod p) X) ≤ C.map (scale m))
    (full : (over ℚ X).rank = r) {d : ℕ → ℕ} (wt : WeightBound C d) :
    let h := (over (ZMod p) X).rank
    p^(2*(r-h)) * (∏ i ∈ range h, d (h-i)) ≤ r.descFactorial h * minorSum X := by
  apply weighted_minors X full
  exact fun j hj V hV => wt.scaled hm j hj V (hV.trans code)

/-- The general factorial threshold in Theorem 6 rules out every rank-loss
competitor for a code whose nonzero words each use at least D labels. -/
theorem factorial_rank_loss (X : Matrix (Fin r) E ℤ)
    (C : Submodule (ZMod p) (E → ZMod p)) (m : E → ZMod p) (hm : ∀ i, m i ≠ 0)
    (code : words (over (ZMod p) X) ≤ C.map (scale m))
    (full : (over ℚ X).rank = r) (loss : (over (ZMod p) X).rank < r)
    {D : ℕ} (wt : ∀ w ∈ C, w ≠ 0 → D ≤ (univ.filter fun i => w i ≠ 0).card)
    (large : (Module.finrank (ZMod p) C + 1).factorial * D ≤ p^2) :
    D^r ≤ minorSum X := by
  let h := (over (ZMod p) X).rank
  have dim : h ≤ Module.finrank (ZMod p) C := by
    unfold h
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.finrank_mono code).trans (Submodule.finrank_map_le _ _)
  have bound : p^(2*(r-h)) * D^h ≤ r.descFactorial h * minorSum X := by
    simpa only [h,prod_const,card_range] using
      weighted_minors_of_lift X C m hm code full (weightBound_of_minimum wt)
  have base : (h+1).factorial * D ≤ p^2 :=
    (Nat.mul_le_mul_right _ (Nat.factorial_le (Nat.succ_le_succ dim))).trans large
  have growth : (h+1) * D ≤ p^2 * 1 := by
    rw [mul_one]
    exact (Nat.mul_le_mul_right _ (Nat.self_le_factorial _)).trans base
  have init : (h+1).factorial * D^(h+1) ≤ p^2 * 1^(h+1) * D^h := by
    rw [one_pow,mul_one,pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_right _ base
  simpa only [one_pow,one_mul] using propagate loss init growth bound

end GeneralMatrix

section SingleRow

variable {E : Type*} [LinearOrder E] [Fintype E] {p : ℕ} [Fact p.Prime]

/-- Every nonzero codeword gives a one-row competitor, with no rank loss,
whose squared volume equals the word's Hamming weight. -/
theorem one_row_competitor (C : Submodule (ZMod p) (E → ZMod p))
    (w : E → ZMod p) (hw : w ∈ C) (hn : w ≠ 0) :
    ∃ (m : E → ZMod p) (X : Matrix (Fin 1) E ℤ),
      (∀ i, m i ≠ 0) ∧ words (over (ZMod p) X) ≤ C.map (scale m) ∧
      (over ℚ X).rank = 1 ∧ (over (ZMod p) X).rank = 1 ∧
      minorSum X = (univ.filter fun i => w i ≠ 0).card := by
  let m := fun i => if w i = 0 then 1 else (w i)⁻¹
  let X : Matrix (Fin 1) E ℤ := Matrix.of fun _ i => if w i = 0 then 0 else 1
  have ex : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i,hi⟩ := ex
  have full (K : Type) [Field K] : (over K X).rank = 1 := by
    have ind : LinearIndependent K (over K X).row := by
      rw [linearIndependent_unique_iff]
      intro h
      have eq := congrFun h i
      change ((if w i = 0 then 0 else 1 : ℤ) : K) = 0 at eq
      simp [hi] at eq
    exact ind.rank_matrix.trans (Fintype.card_fin _)
  refine ⟨m,X,?_,?_,full ℚ,full (ZMod p),?_⟩
  · intro j
    by_cases hj : w j = 0 <;> simp [m,hj]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨w,hw,?_⟩
    funext k
    change m k * w k = ((if w k = 0 then 0 else 1 : ℤ) : ZMod p)
    by_cases hk : w k = 0 <;> simp [m,hk]
  · rw [minorSum,nonzeroBases,sum_filter,powersetCard_one,sum_map,card_eq_sum_ones,sum_filter]
    refine sum_congr rfl ?_
    intro k _
    by_cases hk : w k = 0 <;>
      simp [minor,orderEmbOfFin_singleton,X,hk]


/-- For sufficiently large p every competitor is matched or improved by a
matrix which retains its full rank on reduction. Cross multiplication avoids
choosing real roots of the two squared row volumes. -/
theorem reduce_to_retained_rank (C : Submodule (ZMod p) (E → ZMod p))
    {D : ℕ} (wt : ∀ w ∈ C, w ≠ 0 → D ≤ (univ.filter fun i => w i ≠ 0).card)
    (att : ∃ w ∈ C, w ≠ 0 ∧ (univ.filter fun i => w i ≠ 0).card = D)
    (large : (Module.finrank (ZMod p) C + 1).factorial * D ≤ p^2)
    {r : ℕ} (hr : 0 < r) (X : Matrix (Fin r) E ℤ)
    (m : E → ZMod p) (hm : ∀ i, m i ≠ 0)
    (code : words (over (ZMod p) X) ≤ C.map (scale m))
    (full : (over ℚ X).rank = r) :
    ∃ (s : ℕ) (n : E → ZMod p) (Y : Matrix (Fin s) E ℤ),
      0 < s ∧ (∀ i, n i ≠ 0) ∧ words (over (ZMod p) Y) ≤ C.map (scale n) ∧
      (over ℚ Y).rank = s ∧ (over (ZMod p) Y).rank = s ∧
      minorSum Y ^ r ≤ minorSum X ^ s := by
  by_cases loss : (over (ZMod p) X).rank < r
  · have bound := factorial_rank_loss X C m hm code full loss wt large
    obtain ⟨w,hw,hn,eq⟩ := att
    obtain ⟨n,Y,hne,cy,fy,ry,vol⟩ := one_row_competitor C w hw hn
    refine ⟨1,n,Y,Nat.one_pos,hne,cy,fy,ry,?_⟩
    rwa [vol,eq,pow_one]
  · have le := (over (ZMod p) X).rank_le_card_height
    rw [Fintype.card_fin] at le
    exact ⟨r,m,X,hr,hm,code,full,le_antisymm le (le_of_not_gt loss),le_rfl⟩

end SingleRow

end ForcedLatticeStages.MinorBounds
