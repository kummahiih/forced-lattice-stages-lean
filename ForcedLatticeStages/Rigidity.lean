import ForcedLatticeStages.Exchange

/-!
# Signs forced by an optimal column copy

For a full-rank integer row matrix, if two columns never occur together
in a basis then they are parallel. Copying one onto the other scales all
affected maximal minors by the same rational number. If the copied-over
column was nonzero and the Gram determinant is unchanged, this number is
a sign. This is the matrix rigidity step of Theorem 5.
-/

namespace ForcedLatticeStages.Rigidity

open Finset MinorBounds Exchange

variable {E : Type} [LinearOrder E] [Fintype E] {r : ℕ}
    {X : Matrix (Fin r) E ℤ} {i j : E}

/-- Every independent family of columns extends to a nonzero maximal minor. -/
theorem extend_basis (full : (over ℚ X).rank = r) {s : Finset E}
    (ind : LinearIndepOn ℚ (over ℚ X).col (s : Set E)) :
    ∃ B ∈ nonzeroBases X, s ⊆ B := by
  obtain ⟨B,sub,card,li,_⟩ := span_selection (s := s) ind
  rw [← Matrix.rank_eq_finrank_span_cols,full] at card
  exact ⟨B,mem_bases.mpr ⟨card,li⟩,sub⟩

omit [Fintype E] [LinearOrder E] in
theorem nonzero_over (nz : X.col i ≠ 0) : (over ℚ X).col i ≠ 0 := by
  intro eq
  apply nz
  funext k
  exact Int.cast_eq_zero.mp (show (X k i : ℚ) = 0 from congrFun eq k)

/-- If no basis uses both coordinates, the second is a rational multiple
of the first nonzero column. -/
theorem parallel (full : (over ℚ X).rank = r) (nz : X.col i ≠ 0)
    (disjoint : ∀ B ∈ nonzeroBases X, i ∈ B → j ∉ B) :
    ∃ t : ℚ, t • (over ℚ X).col i = (over ℚ X).col j := by
  apply Submodule.mem_span_singleton.mp
  by_contra outside
  have one : LinearIndepOn ℚ (over ℚ X).col {i} :=
    (linearIndepOn_singleton_iff ℚ).mpr (nonzero_over nz)
  have pair : LinearIndepOn ℚ (over ℚ X).col (({j,i} : Finset E) : Set E) := by
    rw [coe_insert,coe_singleton]
    apply one.insert
    rwa [Set.image_singleton]
  obtain ⟨B,hb,inc⟩ := extend_basis full pair
  exact disjoint B hb (inc (by simp)) (inc (by simp))

omit [Fintype E] in
/-- Scaling one column of a maximal minor scales its determinant. -/
theorem scaled_minor {t : ℚ} {c : Fin r → ℤ}
    (par : t • (over ℚ X).col i = fun k => (c k : ℚ))
    (B : Finset E) (card : B.card = r) :
    (minor (X.updateCol i c) B : ℚ) =
      if i ∈ B then t * (minor X B : ℚ) else (minor X B : ℚ) := by
  rw [minor,minor,dite_eq_left card,dite_eq_left card]
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi]
    obtain ⟨a,rfl⟩ := (show i ∈ Set.range (B.orderEmbOfFin card) from by
      rw [range_orderEmbOfFin]
      exact hi)
    let f := B.orderEmbOfFin card
    let A := over ℚ (X.submatrix id f)
    let Y := over ℚ ((X.updateCol (f a) c).submatrix id f)
    have eq : Y = A.updateCol a (t • fun k => A k a) := by
      ext k b
      change ((X.updateCol (f a) c) k (f b) : ℚ) = _
      by_cases h : b = a
      · subst b
        rw [Matrix.updateCol_self, Matrix.updateCol_self]
        exact (congrFun par k).symm
      · rw [Matrix.updateCol_ne h,Matrix.updateCol_ne (fun he => h (f.injective he))]
        rfl
    have result : Y.det = t * A.det := by
      rw [eq,Matrix.det_updateCol_smul,Matrix.updateCol_eq_self]
    change ((Int.castRingHom ℚ).mapMatrix _).det =
      t * ((Int.castRingHom ℚ).mapMatrix _).det at result
    rw [← RingHom.map_det,← RingHom.map_det] at result
    exact result
  · rw [ite_eq_right hi]
    have eq : (X.updateCol i c).submatrix id (B.orderEmbOfFin card) =
        X.submatrix id (B.orderEmbOfFin card) := by
      ext k b
      exact Matrix.updateCol_ne (fun he => hi (he ▸ B.orderEmbOfFin_mem card b))
    rw [eq]

theorem gram_all (Y : Matrix (Fin r) E ℤ) :
    ((Y * Y.transpose).det : ℚ) = ∑ B ∈ univ.powersetCard r, contribution Y B := by
  rw [gram_expansion,nonzeroBases]
  exact sum_filter_of_ne fun B _ hn hz => hn (by simp [contribution,hz])

/-- Sum of squared maximal minors using the chosen position. -/
noncomputable def mass (X : Matrix (Fin r) E ℤ) (i : E) : ℚ :=
  ∑ B ∈ (univ.powersetCard r).filter (fun B => i ∈ B), contribution X B

theorem mass_pos (full : (over ℚ X).rank = r) (nz : X.col i ≠ 0) : 0 < mass X i := by
  have one : LinearIndepOn ℚ (over ℚ X).col (({i} : Finset E) : Set E) := by
    rw [coe_singleton]
    exact (linearIndepOn_singleton_iff ℚ).mpr (nonzero_over nz)
  obtain ⟨B,hb,inc⟩ := extend_basis full one
  exact sum_pos' (fun T _ => sq_nonneg _) ⟨B,
    mem_filter.mpr ⟨(mem_filter.mp hb).1,inc (mem_singleton_self _)⟩,term_pos hb⟩

/-- Change in Gram determinant under a rational scaling that remains integral. -/
theorem gram_scale {t : ℚ} {c : Fin r → ℤ}
    (par : t • (over ℚ X).col i = fun k => (c k : ℚ)) :
    let Y := X.updateCol i c
    ((Y * Y.transpose).det : ℚ) =
      ((X * X.transpose).det : ℚ) + (t^2 - 1) * mass X i := by
  dsimp only
  rw [gram_all,gram_all,mass,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro B hb
  rw [contribution,contribution,scaled_minor par B (mem_powersetCard.mp hb).2]
  split <;> ring

/-- Zeroing a nonzero column strictly decreases the Gram determinant.
This remains true even if the deletion causes rank loss. -/
theorem gram_zero_lt (full : (over ℚ X).rank = r) (nz : X.col i ≠ 0) :
    let Y := X.updateCol i 0
    (Y * Y.transpose).det < (X * X.transpose).det := by
  have eq := gram_scale (X := X) (i := i) (t := 0) (c := 0) (by ext; simp)
  have pos := mass_pos full nz
  dsimp only at eq ⊢
  let Y := X.updateCol i 0
  have lt : ((Y * Y.transpose).det : ℚ) < ((X * X.transpose).det : ℚ) := by
    rw [eq]
    linarith
  exact_mod_cast lt

/-- Rigidity step in Theorem 5. The equal Gram determinant is exactly the
equality from the two copy comparisons, once joint bases have been excluded. -/
theorem sign_of_copy (full : (over ℚ X).rank = r) (nz : X.col i ≠ 0)
    (disjoint : ∀ B ∈ nonzeroBases X, i ∈ B → j ∉ B)
    (equal : (X * X.transpose).det =
      ((X.updateCol i (X.col j)) * (X.updateCol i (X.col j)).transpose).det) :
    X.col i = X.col j ∨ X.col i = -X.col j := by
  obtain ⟨t,par⟩ := parallel full nz disjoint
  have eq := gram_scale (c := X.col j) par
  dsimp only at eq
  rw [← equal] at eq
  have hz : (t^2 - 1) * mass X i = 0 := by linarith
  have sq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (mass_pos full nz).ne')
  rcases sq_eq_one_iff.mp sq with rfl | rfl
  · rw [one_smul] at par
    left
    funext a
    exact Int.cast_inj (α := ℚ) |>.mp (congrFun par a)
  · rw [neg_one_smul] at par
    right
    funext a
    have eq' : -(X a i : ℚ) = (X a j : ℚ) := congrFun par a
    change X a i = -X a j
    exact_mod_cast (neg_eq_iff_eq_neg.mp eq')

end ForcedLatticeStages.Rigidity
