import ForcedLatticeStages.CauchyBinet
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Proposition 8. Bounds from basis exchanges

An integral row matrix of ordinary rank r admits one exchange minor per
nonzero column outside a chosen basis. Their contributions can be bounded
using only the projected covolumes. For a finite-index subgroup of the
standard integer lattice we derive this comparison from its relative indices.
The theorem `rank_interval` gives a minimizing matrix, a lower certificate,
and all coordinate upper bounds. We compare squared volumes before taking roots.
-/

namespace ForcedLatticeStages.Exchange

open Finset MinorBounds

variable {E : Type} [LinearOrder E] [Fintype E] {r : ℕ}

/-- Nonzero maximal minors correspond to bases over the rationals. -/
theorem mem_bases {X : Matrix (Fin r) E ℤ} {B : Finset E} :
    B ∈ nonzeroBases X ↔ B.card = r ∧ LinearIndepOn ℚ (over ℚ X).col (B : Set E) := by
  simp only [nonzeroBases,mem_filter,mem_powersetCard,subset_univ,true_and]
  apply and_congr_right
  intro card
  let A := X.submatrix id (B.orderEmbOfFin card)
  let f := B.orderIsoOfFin card
  rw [minor,dite_eq_left card]
  change A.det ≠ 0 ↔ _
  have eq : (over ℚ A).det = (A.det : ℚ) := by
    change ((Int.castRingHom ℚ).mapMatrix A).det = _
    rw [← RingHom.map_det]
    rfl
  constructor
  · intro hn
    have ind : LinearIndependent ℚ (over ℚ A).col :=
      Matrix.linearIndependent_cols_of_det_ne_zero (by rw [eq]; exact_mod_cast hn)
    have li := ind.comp f.symm f.symm.injective
    have same : (over ℚ A).col ∘ f.symm = fun i : B => (over ℚ X).col i.val := by
      funext i
      change (over ℚ X).col (f (f.symm i)).val = _
      rw [f.apply_symm_apply]
    rw [same] at li
    exact li
  · intro ind h
    have li : LinearIndependent ℚ (over ℚ A).col :=
      ind.linearIndependent.comp f f.injective
    have unit := Matrix.linearIndependent_col_iff_isUnit.mp li
    have nn := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
    exact nn (by rw [eq,h,Int.cast_zero])

omit [LinearOrder E] [Fintype E] in
private theorem span_card {v : E → Fin r → ℚ} {s : Finset E}
    (hi : LinearIndepOn ℚ v (s : Set E)) :
    Module.finrank ℚ (Submodule.span ℚ (v '' (s : Set E))) = s.card := by
  rw [← Set.range_domRestrict v (s : Set E)]
  exact (linearIndependent_iff_card_eq_finrank_span.mp hi.linearIndependent).symm.trans
    (Fintype.card_coe _)

/-- Each nonzero column outside a basis can be exchanged with a basis
column so the resulting maximal minor is nonzero. -/
theorem exchange {X : Matrix (Fin r) E ℤ} {B : Finset E} (hb : B ∈ nonzeroBases X)
    {j : E} (out : j ∉ B) (nz : (over ℚ X).col j ≠ 0) :
    ∃ i ∈ B, insert j (B.erase i) ∈ nonzeroBases X := by
  classical
  obtain ⟨card,ind⟩ := mem_bases.mp hb
  let v := (over ℚ X).col
  let A := insert j B
  have one : LinearIndepOn ℚ v {j} := (linearIndepOn_singleton_iff ℚ).mpr nz
  have sub : ({j} : Set E) ⊆ (A : Set E) := Set.singleton_subset_iff.mpr (mem_insert_self _ _)
  let T := (one.extend sub).toFinset
  have independent : LinearIndepOn ℚ v (T : Set E) := by
    simpa only [T, Set.coe_toFinset] using one.linearIndepOn_extend sub
  have inc : T ⊆ A := fun _ h => one.extend_subset sub (Set.mem_toFinset.mp h)
  have incl : j ∈ T := Set.mem_toFinset.mpr (one.subset_extend sub (Set.mem_singleton j))
  have span : Submodule.span ℚ (v '' (T : Set E)) = Submodule.span ℚ (v '' (A : Set E)) := by
    simpa only [T, Set.coe_toFinset] using one.span_image_extend_eq_span_image sub
  have size : T.card = r := by
    rw [← span_card independent,span]
    apply le_antisymm
    · simpa only [Module.finrank_pi,Fintype.card_fin] using
        (Submodule.span ℚ (v '' (A : Set E))).finrank_le
    · refine ((span_card ind).trans card).symm.le.trans ?_
      exact Submodule.finrank_mono (Submodule.span_mono
        (Set.image_mono (show (B : Set E) ⊆ (A : Set E) from subset_insert _ _)))
  have diff : (A \ T).card = 1 := by
    rw [card_sdiff_of_subset inc,size, show A.card = r+1 by rw [show A=insert j B from rfl,
      card_insert_of_notMem out,card], Nat.add_sub_cancel_left]
  obtain ⟨i,hi⟩ := card_eq_one.mp diff
  have mem := mem_sdiff.mp (show i ∈ A \ T from hi.symm ▸ mem_singleton_self _)
  have ne : j ≠ i := fun h => mem.2 (h ▸ incl)
  refine ⟨i,(mem_insert.mp mem.1).resolve_left ne.symm,?_⟩
  have eq : insert j (B.erase i) = T := by
    rw [← erase_insert_of_ne ne,← sdiff_singleton_eq_erase,← hi,Finset.sdiff_sdiff_eq_self inc]
  rw [eq]
  exact mem_bases.mpr ⟨size,independent⟩

/-- Exchange label and resulting column set. -/
def swap (B : Finset E) (i j : E) := insert j (B.erase i)

/-- The exchange contribution at one label. P is the projected covolume
for the fixed support U. -/
def best (P : Finset E → ℚ) (B : Finset E) (hb : B.Nonempty) (j : E) :=
  B.inf' hb (fun i => (P (swap B i j))^2)

/-- The squared bound b_U(B). -/
def cost (P : Finset E → ℚ) (U B : Finset E) (hb : B.Nonempty) :=
  (P B)^2 + ∑ j ∈ U \ B, best P B hb j

/-- A witness chooses one exchange for each extra label. -/
def Witness (X : Matrix (Fin r) E ℤ) (U B : Finset E) (f : E → E) : Prop :=
  ∀ j ∈ U \ B, f j ∈ B ∧ swap B (f j) j ∈ nonzeroBases X

theorem choose_witness {X : Matrix (Fin r) E ℤ} {U B : Finset E}
    (hb : B ∈ nonzeroBases X) (hne : B.Nonempty)
    (supp : ∀ j ∈ U, (over ℚ X).col j ≠ 0) : ∃ f, Witness X U B f := by
  obtain ⟨i,hi⟩ := hne
  have ex : ∀ j, ∃ k, j ∈ U \ B → k ∈ B ∧ swap B k j ∈ nonzeroBases X := by
    intro j
    by_cases hj : j ∈ U \ B
    · obtain ⟨k,hk,h⟩ := exchange hb (mem_sdiff.mp hj).2 (supp j (mem_sdiff.mp hj).1)
      exact ⟨k,fun _ => ⟨hk,h⟩⟩
    · exact ⟨i,fun h => (hj h).elim⟩
  choose f hf using ex
  exact ⟨f,hf⟩

/-- The selected minors, including the original basis. -/
def selected (U B : Finset E) (f : E → E) : Finset (Finset E) :=
  insert B ((U \ B).image fun j => swap B (f j) j)

omit [Fintype E] in
private theorem distinct (U B : Finset E) (f : E → E) :
    Set.InjOn (fun j => swap B (f j) j) ((U \ B : Finset E) : Set E) := by
  intro i hi j _ he
  change swap B (f i) i = swap B (f j) j at he
  have mem : i ∈ swap B (f j) j := by rw [← he]; exact mem_insert_self _ _
  exact (mem_insert.mp mem).resolve_right (fun h => (mem_sdiff.mp hi).2 (mem_erase.mp h).2)

omit [Fintype E] in
private theorem original (U B : Finset E) (f : E → E) :
    B ∉ ((U \ B).image fun j => swap B (f j) j) := by
  intro bad
  obtain ⟨j,hj,h⟩ := mem_image.mp bad
  apply (mem_sdiff.mp hj).2
  exact h ▸ (show j ∈ swap B (f j) j from mem_insert_self _ _)

theorem Witness.subset {X : Matrix (Fin r) E ℤ} {U B : Finset E} {f : E → E}
    (hw : Witness X U B f) (hb : B ∈ nonzeroBases X) : selected U B f ⊆ nonzeroBases X := by
  apply insert_subset hb
  intro T ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  exact (hw j hj).2

/-- The nonzero terms of the squared Gram determinant, over ℚ to allow
rational covolume bounds. -/
noncomputable def contribution (X : Matrix (Fin r) E ℤ) (B : Finset E) : ℚ :=
  (minor X B : ℚ)^2

theorem gram_expansion (X : Matrix (Fin r) E ℤ) :
    ((X * X.transpose).det : ℚ) = ∑ T ∈ nonzeroBases X, contribution X T := by
  rw [← minorSum_eq_gram,minorSum,Nat.cast_sum,Int.cast_sum]
  refine sum_congr rfl ?_
  intro T _
  rw [Nat.cast_pow,Int.natAbs_sq,Int.cast_pow]
  rfl

theorem term_pos {X : Matrix (Fin r) E ℤ} {T : Finset E} (h : T ∈ nonzeroBases X) :
    0 < contribution X T := by
  exact sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (mem_filter.mp h).2)

omit [Fintype E] in
theorem sum_selected (X : Matrix (Fin r) E ℤ) (U B : Finset E) (f : E → E) :
    ∑ T ∈ selected U B f, contribution X T =
      contribution X B + ∑ j ∈ U \ B, contribution X (swap B (f j) j) := by
  rw [selected,sum_insert (original _ _ _),sum_image (distinct _ _ _)]

/-- Proposition 8 for a fixed choice of exchange minors. Equality requires
exactly the chosen minors, equality in every projected-volume comparison,
and minimal projected volume at each chosen exchange. -/
theorem witness_estimate {X : Matrix (Fin r) E ℤ} {U B : Finset E}
    {f : E → E} (hb : B ∈ nonzeroBases X) (hne : B.Nonempty)
    (hw : Witness X U B f) (P : Finset E → ℚ)
    (proj : ∀ T ∈ nonzeroBases X, (P T)^2 ≤ contribution X T) :
    cost P U B hne ≤ ((X * X.transpose).det : ℚ) ∧
    (cost P U B hne = ((X * X.transpose).det : ℚ) ↔
      (nonzeroBases X = selected U B f) ∧ (P B)^2 = contribution X B ∧
      ∀ j ∈ U \ B, best P B hne j = (P (swap B (f j) j))^2 ∧
        (P (swap B (f j) j))^2 = contribution X (swap B (f j) j)) := by
  let R := nonzeroBases X \ selected U B f
  have inc := hw.subset hb
  have extra : ∀ T ∈ R, 0 ≤ contribution X T :=
    fun _ h => (term_pos (mem_sdiff.mp h).1).le
  have nn := sum_nonneg extra
  have none : ∑ T ∈ R, contribution X T = 0 ↔ nonzeroBases X = selected U B f := by
    constructor
    · intro eq
      apply Subset.antisymm _ inc
      intro T ht
      by_contra hn
      have z := (sum_eq_zero_iff_of_nonneg extra).mp eq T (mem_sdiff.mpr ⟨ht,hn⟩)
      exact (term_pos ht).ne' z
    · intro eq
      simp [R,eq]
  have orig := proj B hb
  have low : ∀ j ∈ U \ B, best P B hne j ≤ (P (swap B (f j) j))^2 :=
    fun j hj => inf'_le (fun i => (P (swap B i j))^2) (hw j hj).1
  have high : ∀ j ∈ U \ B,
      (P (swap B (f j) j))^2 ≤ contribution X (swap B (f j) j) :=
    fun j hj => proj _ (hw j hj).2
  have small := sum_le_sum low
  have big := sum_le_sum high
  rw [gram_expansion,← sum_sdiff inc,sum_selected,cost]
  change 0 ≤ ∑ T ∈ nonzeroBases X \ selected U B f, contribution X T at nn
  constructor
  · linarith
  constructor
  · intro eq
    have lowEq := (sum_eq_sum_iff_of_le low).mp (by linarith)
    have highEq := (sum_eq_sum_iff_of_le high).mp (by linarith)
    have noneEq : ∑ T ∈ nonzeroBases X \ selected U B f, contribution X T = 0 := by
      linarith
    exact ⟨none.mp noneEq,by linarith,fun j hj => ⟨lowEq j hj,highEq j hj⟩⟩
  · rintro ⟨eq,hP,h⟩
    rw [show ∑ T ∈ nonzeroBases X \ selected U B f, contribution X T = 0 from none.mpr eq,
      zero_add,hP]
    exact congrArg (contribution X B + ·) (sum_congr rfl fun j hj => (h j hj).1.trans (h j hj).2)

/-- The existentially chosen exchange contributions give the lower estimate
for every nonempty basis and any supported set U. -/
theorem lower_estimate {X : Matrix (Fin r) E ℤ} {U B : Finset E}
    (hb : B ∈ nonzeroBases X) (hne : B.Nonempty)
    (supp : ∀ j ∈ U, (over ℚ X).col j ≠ 0)
    (P : Finset E → ℚ) (proj : ∀ T ∈ nonzeroBases X, (P T)^2 ≤ contribution X T) :
    cost P U B hne ≤ ((X * X.transpose).det : ℚ) := by
  obtain ⟨f,hw⟩ := choose_witness hb hne supp
  exact (witness_estimate hb hne hw P proj).1

/-- Actual support of the given integral rows. -/
noncomputable def used (X : Matrix (Fin r) E ℤ) : Finset E :=
  univ.filter (fun j => (over ℚ X).col j ≠ 0)

omit [LinearOrder E] in
theorem mem_used {X : Matrix (Fin r) E ℤ} {j : E} :
    j ∈ used X ↔ (over ℚ X).col j ≠ 0 := by
  simp [used]

theorem basis_subset {X : Matrix (Fin r) E ℤ} {B : Finset E} (hb : B ∈ nonzeroBases X) :
    B ⊆ used X := by
  intro j hj
  exact mem_used.mpr ((mem_bases.mp hb).2.linearIndependent.ne_zero ⟨j,hj⟩)

theorem exists_basis {X : Matrix (Fin r) E ℤ} (full : (over ℚ X).rank = r) :
    (nonzeroBases X).Nonempty := by
  have empty : LinearIndepOn ℚ (over ℚ X).col ((∅ : Finset E) : Set E) := by simp
  obtain ⟨B,_,card,ind,_⟩ := span_selection (s := ∅) empty
  rw [← Matrix.rank_eq_finrank_span_cols,full] at card
  exact ⟨B,mem_bases.mpr ⟨card,ind⟩⟩

/-- Ratio of section volumes giving the covolume of a projection. -/
def ratio (s : Finset E → ℚ) (U B : Finset E) := s U / s (U \ B)

/-- A bound L on all the finite expressions b_U(B) gives the same lower
bound on the squared Gram determinant, with no choice of basis or support
required in the conclusion. -/
theorem rank_bound {X : Matrix (Fin r) E ℤ} (hr : 0 < r)
    (full : (over ℚ X).rank = r) (s : Finset E → ℚ) {L : ℚ}
    (lower : ∀ U B : Finset E, B ⊆ U → B.card = r → ∀ h : B.Nonempty,
      L ≤ cost (ratio s U) U B h)
    (proj : ∀ T ∈ nonzeroBases X, (ratio s (used X) T)^2 ≤ contribution X T) :
    L ≤ ((X * X.transpose).det : ℚ) := by
  obtain ⟨B,hb⟩ := exists_basis full
  have card := (mem_bases.mp hb).1
  have hne : B.Nonempty := card_pos.mp (by rwa [card])
  exact (lower _ _ (basis_subset hb) card hne).trans
    (lower_estimate hb hne (fun _ hj => mem_used.mp hj) _ proj)

/-- Index factorization through a projection on an arbitrary subgroup A. -/
theorem projection_index {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (L A : AddSubgroup G) (f : G →+ H) (onto : A.map f = ⊤) :
    L.relIndex A = L.relIndex (f.ker ⊓ A) * ((L ⊓ A).map f).index := by
  let M := L ⊓ A
  have sm : M ≤ A := inf_le_right
  have modular : (M ⊔ f.ker) ⊓ A = M ⊔ f.ker ⊓ A := by
    refine le_antisymm ?_ (sup_le (le_inf le_sup_left sm)
      (le_inf (inf_le_left.trans le_sup_right) inf_le_right))
    rintro x ⟨hx,ha⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    refine AddSubgroup.mem_sup.mpr ⟨y,hy,z,⟨hz,?_⟩,rfl⟩
    simpa using A.sub_mem ha (sm hy)
  have rel : M.relIndex (f.ker ⊓ A) = L.relIndex (f.ker ⊓ A) := by
    rw [← AddSubgroup.inf_relIndex_right M, ← AddSubgroup.inf_relIndex_right L]
    simp only [M,inf_assoc,inf_of_le_right (show f.ker ⊓ A ≤ A from inf_le_right)]
  have step := AddSubgroup.relIndex_inf_mul_relIndex M (M ⊔ f.ker) A
  rw [inf_of_le_left (show M ≤ M ⊔ f.ker from le_sup_left),modular,
    AddSubgroup.relIndex_sup_left,rel,← AddSubgroup.comap_map_eq,
    AddSubgroup.relIndex_comap,onto,AddSubgroup.relIndex_top_right] at step
  exact ((AddSubgroup.inf_relIndex_right L A).symm.trans step.symm)

/-- Project a vector to the coordinates in T in increasing order. -/
def project (T : Finset E) (card : T.card = r) : (E → ℤ) →+ (Fin r → ℤ) where
  toFun x i := x (T.orderEmbOfFin card i)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype E] in
theorem project_onto {T U : Finset E} (card : T.card = r) (sub : T ⊆ U) :
    (axes (U : Set E)).map (project T card) = ⊤ := by
  apply top_unique
  intro y _
  let f := T.orderEmbOfFin card
  refine ⟨Function.extend f y 0,?_,funext (f.injective.extend_apply y 0)⟩
  intro j hj
  exact Function.extend_apply' (f := f) y (0 : E → ℤ) j (by
    rintro ⟨i,rfl⟩
    exact hj (sub (T.orderEmbOfFin_mem card i)))

omit [Fintype E] in
theorem project_kernel {T U : Finset E} (card : T.card = r) :
    (project T card).ker ⊓ axes (U : Set E) = axes (↑(U \ T) : Set E) := by
  ext x
  constructor
  · rintro ⟨hx,hu⟩ j hj
    by_cases h : j ∈ T
    · obtain ⟨i,rfl⟩ := (show j ∈ Set.range (T.orderEmbOfFin card) from
        by rw [range_orderEmbOfFin]; exact h)
      exact congrFun (AddMonoidHom.mem_ker.mp hx) i
    · exact hu j (fun m => hj (mem_sdiff.mpr ⟨m,h⟩))
  · intro hx
    refine ⟨AddMonoidHom.mem_ker.mpr (funext fun i => ?_), fun j hj =>
      hx j (fun h => hj (mem_sdiff.mp h).1)⟩
    exact hx _ (fun h => (mem_sdiff.mp h).2 (T.orderEmbOfFin_mem card i))

/-- The measured section volume for an integral lattice. -/
noncomputable def reading (L : AddSubgroup (E → ℤ)) (U : Finset E) : ℚ :=
  (L.relIndex (axes (U : Set E)) : ℚ)

omit [Fintype E] in
theorem ratio_index (L : AddSubgroup (E → ℤ)) [L.FiniteIndex]
    {T U : Finset E} (card : T.card = r) (sub : T ⊆ U) :
    ratio (reading L) U T = (((L ⊓ axes (U : Set E)).map (project T card)).index : ℚ) := by
  have eq := projection_index L (axes (U : Set E)) _ (project_onto card sub)
  rw [project_kernel] at eq
  have hn : L.relIndex (axes (↑(U \ T) : Set E)) ≠ 0 :=
    ne_zero_of_dvd_ne_zero AddSubgroup.index_ne_zero_of_finite
      (AddSubgroup.relIndex_dvd_index_of_normal _ _)
  rw [ratio,reading,reading,eq,Nat.cast_mul,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast hn)]

/-- For a square nonsingular integer matrix the subgroup generated by its
rows has index exactly the absolute value of the determinant. -/
theorem row_index (A : Matrix (Fin r) (Fin r) ℤ) (nz : A.det ≠ 0) :
    (AddSubgroup.closure (Set.range A.row)).index = A.det.natAbs := by
  let S := Submodule.span ℤ (Set.range A.row)
  have ind : LinearIndependent ℤ A.row := Matrix.linearIndependent_rows_of_det_ne_zero nz
  let b := Pi.basisFun ℤ (Fin r)
  have matrix : b.toMatrix (Subtype.val ∘ Module.Basis.span ind) = A.transpose := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Function.comp_apply,Module.Basis.span_apply]
    exact Pi.basisFun_repr ℤ _ (A.row j) i
  have eq := Submodule.natAbs_det_basis_change b S (Module.Basis.span ind)
  rw [Module.Basis.det_apply,matrix,Matrix.det_transpose] at eq
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact eq.symm

/-- Containment of all rows in a subgroup forces the subgroup's index to
divide the determinant. -/
theorem index_le (A : Matrix (Fin r) (Fin r) ℤ) (nz : A.det ≠ 0)
    (L : AddSubgroup (Fin r → ℤ)) (rows : ∀ i, A.row i ∈ L) :
    L.index ≤ A.det.natAbs := by
  have inc : AddSubgroup.closure (Set.range A.row) ≤ L := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact rows i
  have dvd := AddSubgroup.index_dvd_of_le inc
  rw [row_index A nz] at dvd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd

/-- The measured projection covolume bounds each nonzero maximal minor.
This derives the projection input from lattice membership alone. -/
theorem projection_bound (L : AddSubgroup (E → ℤ)) [L.FiniteIndex]
    (X : Matrix (Fin r) E ℤ) (rows : ∀ i, X.row i ∈ L)
    (T : Finset E) (ht : T ∈ nonzeroBases X) :
    (ratio (reading L) (used X) T)^2 ≤ contribution X T := by
  have card := (mem_bases.mp ht).1
  let A := X.submatrix id (T.orderEmbOfFin card)
  let N := (L ⊓ axes (used X : Set E)).map (project T card)
  have he : minor X T = A.det := by rw [minor,dite_eq_left card]
  have nz : A.det ≠ 0 := he ▸ (mem_filter.mp ht).2
  have contain : ∀ i, A.row i ∈ N := by
    intro i
    refine ⟨X.row i,⟨rows i,?_⟩,rfl⟩
    intro j hj
    have eq : (over ℚ X).col j = 0 := by
      by_contra h
      exact hj (mem_used.mpr h)
    have z := congrFun eq i
    change (X i j : ℚ) = 0 at z
    exact Int.cast_eq_zero.mp z
  have le : (N.index : ℚ) ≤ A.det.natAbs := by exact_mod_cast index_le A nz N contain
  rw [ratio_index L card (basis_subset ht),contribution,he]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) le 2).trans_eq ?_
  have eq := congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_sq A.det)
  simpa only [Int.cast_pow,Int.cast_natCast] using eq

/-- Proposition 8, lower estimate for finite-index sublattices of the
standard integer lattice. Both the support and exchange basis are selected
inside the proof. A common lower bound L on the finite list of b_U(B)
is valid for every full-row-rank competitor. -/
theorem integral_rank_bound (M : AddSubgroup (E → ℤ)) [M.FiniteIndex]
    (X : Matrix (Fin r) E ℤ) (rows : ∀ i, X.row i ∈ M)
    (hr : 0 < r) (full : (over ℚ X).rank = r) {L : ℚ}
    (lower : ∀ U B : Finset E, B ⊆ U → B.card = r → ∀ h : B.Nonempty,
      L ≤ cost (ratio (reading M) U) U B h) :
    L ≤ ((X * X.transpose).det : ℚ) :=
  rank_bound hr full (reading M) lower (projection_bound M X rows)

/-- A finite-index subgroup of a coordinate grid has a row basis with
absolute determinant equal to its index. -/
theorem square_competitor (N : AddSubgroup (Fin r → ℤ)) (hn : N.index ≠ 0) :
    ∃ A : Matrix (Fin r) (Fin r) ℤ, (∀ i, A.row i ∈ N) ∧ A.det.natAbs = N.index := by
  let f := DistribSMul.toLinearMap ℤ (Fin r → ℤ) N.index
  have inj : Function.Injective f := by
    intro x y he
    funext i
    have eq := congrFun he i
    simp only [f,DistribSMul.toLinearMap_apply,Pi.smul_apply,nsmul_eq_mul] at eq
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) eq
  have inc : f.range ≤ N.toIntSubmodule := by
    rintro _ ⟨x,rfl⟩
    exact N.nsmul_index_mem x
  have rank : Module.finrank ℤ N.toIntSubmodule = r := by
    have eq : Module.finrank ℤ (Fin r → ℤ) = r := by simp
    apply le_antisymm (N.toIntSubmodule.finrank_le.trans_eq eq)
    exact (f.finrank_range_of_inj inj |>.trans eq).symm.le.trans (Submodule.finrank_mono inc)
  let b := Module.finBasisOfFinrankEq ℤ N.toIntSubmodule rank
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i => (b i).val)
  have matrix : (Pi.basisFun ℤ (Fin r)).toMatrix (Subtype.val ∘ b) = A.transpose := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Function.comp_apply]
    exact Pi.basisFun_repr ℤ _ (b j).val i
  have eq := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin r)) N.toIntSubmodule b
  rw [Module.Basis.det_apply,matrix,Matrix.det_transpose] at eq
  exact ⟨A,fun i => (b i).property,eq⟩

/-- A nonzero maximal minor certifies full rational row rank. -/
theorem full_of_basis {X : Matrix (Fin r) E ℤ} {B : Finset E}
    (hb : B ∈ nonzeroBases X) : (over ℚ X).rank = r := by
  obtain ⟨card,ind⟩ := mem_bases.mp hb
  have upper := (over ℚ X).rank_le_card_height
  rw [Fintype.card_fin] at upper
  apply le_antisymm upper
  rw [Matrix.rank_eq_finrank_span_cols]
  exact ((span_card ind).trans card).symm.le.trans
    (Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _)))

theorem gram_section {X : Matrix (Fin r) E ℤ} {B : Finset E}
    (hb : B ∈ nonzeroBases X) (rows : ∀ i, X.row i ∈ axes (B : Set E)) :
    ((X * X.transpose).det : ℚ) = (minor X B : ℚ)^2 := by
  have supp : used X ⊆ B := by
    intro j hj
    by_contra h
    apply (mem_used.mp hj)
    funext i
    change (X.row i j : ℚ) = 0
    rw [rows i j h,Int.cast_zero]
  have only : nonzeroBases X = {B} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hb,?_⟩
    intro T ht
    exact eq_of_subset_of_card_le ((basis_subset ht).trans supp)
      ((mem_bases.mp hb).1.trans (mem_bases.mp ht).1.symm).le
  rw [gram_expansion,only,sum_singleton,contribution]

/-- Proposition 8, upper estimate. Every measured coordinate section
produces a full-row-rank competitor of exactly that volume. -/
theorem coordinate_competitor (M : AddSubgroup (E → ℤ)) [M.FiniteIndex]
    (B : Finset E) (card : B.card = r) :
    ∃ X : Matrix (Fin r) E ℤ, (∀ i, X.row i ∈ M) ∧ (over ℚ X).rank = r ∧
      ((X * X.transpose).det : ℚ) = (reading M B)^2 := by
  let N := (M ⊓ axes (B : Set E)).map (project B card)
  have idx : M.relIndex (axes (B : Set E)) = N.index := by
    have eq := projection_index M (axes (B : Set E)) _ (project_onto card (Subset.refl B))
    rw [project_kernel,Finset.sdiff_self,coe_empty,axes_empty,AddSubgroup.relIndex_bot_right,one_mul] at eq
    exact eq
  have hn : N.index ≠ 0 := by
    rw [← idx]
    exact ne_zero_of_dvd_ne_zero AddSubgroup.index_ne_zero_of_finite
      (AddSubgroup.relIndex_dvd_index_of_normal _ _)
  obtain ⟨A,rows,vol⟩ := square_competitor N hn
  have lift : ∀ i, ∃ y ∈ M ⊓ axes (B : Set E), project B card y = A.row i := rows
  choose y hy hm using lift
  let X : Matrix (Fin r) E ℤ := Matrix.of y
  have eq : minor X B = A.det := by
    have sub : X.submatrix id (B.orderEmbOfFin card) = A := by
      ext i j
      exact congrFun (hm i) j
    rw [minor,dite_eq_left card,sub]
  have hb : B ∈ nonzeroBases X := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ B,card⟩,?_⟩
    rw [eq]
    exact Int.natAbs_pos.mp (by rw [vol]; exact Nat.pos_of_ne_zero hn)
  refine ⟨X,fun i => (hy i).1,full_of_basis hb,?_⟩
  rw [gram_section hb (fun i => (hy i).2),eq,reading,idx,← vol]
  have sq := congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_sq A.det)
  simpa only [Int.cast_pow,Int.cast_natCast] using sq.symm

/-- Proposition 8 for integral full lattices, in squared-volume form.
The conclusion includes an actual minimizer, a specific support and basis
providing its lower certificate, and every coordinate-section upper bound. -/
theorem rank_interval (M : AddSubgroup (E → ℤ)) [M.FiniteIndex] (hr : 0 < r)
    (er : r ≤ Fintype.card E) :
    ∃ X : Matrix (Fin r) E ℤ, (∀ i, X.row i ∈ M) ∧ (over ℚ X).rank = r ∧
      (∀ Y : Matrix (Fin r) E ℤ, (∀ i, Y.row i ∈ M) → (over ℚ Y).rank = r →
        (X * X.transpose).det ≤ (Y * Y.transpose).det) ∧
      (∃ B : Finset E, B ⊆ used X ∧ B.card = r ∧ ∃ h : B.Nonempty,
        cost (ratio (reading M) (used X)) (used X) B h ≤ ((X * X.transpose).det : ℚ)) ∧
      ∀ T : Finset E, T.card = r → ((X * X.transpose).det : ℚ) ≤ (reading M T)^2 := by
  classical
  let attained (n : ℕ) := ∃ X : Matrix (Fin r) E ℤ,
    (∀ i, X.row i ∈ M) ∧ (over ℚ X).rank = r ∧ minorSum X = n
  have someValue : ∃ n, attained n := by
    obtain ⟨B,hb⟩ := powersetCard_nonempty.mpr (show r ≤ (univ : Finset E).card by simpa)
    obtain ⟨A,rows,full,_⟩ := coordinate_competitor M B (mem_powersetCard.mp hb).2
    exact ⟨minorSum A,A,rows,full,rfl⟩
  obtain ⟨X,rows,full,vol⟩ := Nat.find_spec someValue
  have least (Y : Matrix (Fin r) E ℤ) (hy : ∀ i, Y.row i ∈ M) (fy : (over ℚ Y).rank = r) :
      (X * X.transpose).det ≤ (Y * Y.transpose).det := by
    have le : minorSum X ≤ minorSum Y := by
      rw [vol]
      exact Nat.find_min' someValue ⟨Y,hy,fy,rfl⟩
    rw [← minorSum_eq_gram,← minorSum_eq_gram]
    exact_mod_cast le
  refine ⟨X,rows,full,least,?_,?_⟩
  · obtain ⟨B,hb⟩ := exists_basis full
    have card := (mem_bases.mp hb).1
    have hne : B.Nonempty := card_pos.mp (by rwa [card])
    exact ⟨B,basis_subset hb,card,hne,
      lower_estimate hb hne (fun _ hj => mem_used.mp hj) _ (projection_bound M X rows)⟩
  · intro T ht
    obtain ⟨Y,hy,fy,eq⟩ := coordinate_competitor M T ht
    rw [← eq]
    exact_mod_cast least Y hy fy

end ForcedLatticeStages.Exchange
