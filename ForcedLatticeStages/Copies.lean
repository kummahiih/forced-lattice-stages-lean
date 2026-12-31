import ForcedLatticeStages.Compression
import ForcedLatticeStages.Exchange
import ForcedLatticeStages.Rigidity

/-!
# Copying one column onto another

Zeroing a column deletes exactly the terms using it in the squared
minor sum. In a matrix with two equal columns, zeroing either one
therefore gives the same Gram determinant. This yields the equality
conditions for the two competing column copies.
-/

namespace ForcedLatticeStages.Compression

open Finset MinorBounds Exchange

variable {E : Type} [LinearOrder E] [Fintype E] {r : ℕ} {i j : E}

omit [Fintype E] in
private theorem minor_keep (X : Matrix (Fin r) E ℤ) {B : Finset E} (h : i ∉ B) :
    minor (X.updateCol i 0) B = minor X B := by
  unfold minor
  split
  next card =>
    congr 1
    ext a b
    change X.updateCol i 0 a (B.orderEmbOfFin card b) = _
    apply Matrix.updateCol_ne
    intro he
    exact h (he ▸ (B.orderIsoOfFin card b).property)
  next => rfl

private theorem drop_bases (X : Matrix (Fin r) E ℤ) (i : E) :
    nonzeroBases (X.updateCol i 0) = (nonzeroBases X).filter (i ∉ ·) := by
  ext B
  by_cases hi : i ∈ B
  · have hn : B ∉ nonzeroBases (X.updateCol i 0) := by
      intro hb
      apply (mem_bases.mp hb).2.linearIndependent.ne_zero ⟨i,hi⟩
      funext a
      change ((X.updateCol i 0 a i : ℤ) : ℚ) = 0
      rw [Matrix.updateCol_self]
      simp
    simp [hn,hi]
  · simp [nonzeroBases, minor_keep X hi, hi]

private theorem no_duplicate_basis (X : Matrix (Fin r) E ℤ) (hij : i ≠ j) :
    ∀ B ∈ nonzeroBases (X.updateCol i (X.col j)), i ∈ B → j ∉ B := by
  intro B hb hi hj
  apply hij
  apply congrArg Subtype.val
    ((mem_bases.mp hb).2.linearIndependent.injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) ?_)
  funext a
  change ((X.updateCol i (X.col j) a i : ℤ) : ℚ) = ((X.updateCol i (X.col j) a j : ℤ) : ℚ)
  rw [Matrix.updateCol_self, Matrix.updateCol_ne hij.symm]
  rfl

private theorem swap_gram (X : Matrix (Fin r) E ℤ) (hij : i ≠ j) :
    let A := (X.updateCol i (X.col j)).updateCol j 0
    let B := X.updateCol i 0
    A * A.transpose = B * B.transpose := by
  intro A B
  have match_col (k : E) (a : Fin r) : A a k = B a (Equiv.swap i j k) := by
    by_cases hi : k = i
    · subst k
      simp [A,B,Matrix.updateCol_ne hij,Matrix.updateCol_ne hij.symm]
    by_cases hj : k = j
    · subst k
      simp [A,B]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    simp [A,B,hi,hj]
  ext a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [← Equiv.sum_comp (Equiv.swap i j) (fun k => B a k * B b k)]
  simp only [match_col]

private noncomputable def volume (X : Matrix (Fin r) E ℤ) : ℚ := (X * X.transpose).det

/-- Contribution of minors using the first column and omitting the second. -/
noncomputable def singlePart (X : Matrix (Fin r) E ℤ) (i j : E) : ℚ :=
  ∑ B ∈ (nonzeroBases X).filter (fun B => i ∈ B ∧ j ∉ B), contribution X B

/-- Contribution of minors using both columns. -/
noncomputable def bothPart (X : Matrix (Fin r) E ℤ) (i j : E) : ℚ :=
  ∑ B ∈ (nonzeroBases X).filter (fun B => i ∈ B ∧ j ∈ B), contribution X B

private noncomputable def neither (X : Matrix (Fin r) E ℤ) (i j : E) : ℚ :=
  ∑ B ∈ (nonzeroBases X).filter (fun B => i ∉ B ∧ j ∉ B), contribution X B

private theorem neither_flip (X : Matrix (Fin r) E ℤ) (i j : E) :
    neither X i j = neither X j i := by
  simp only [neither, and_comm]

private theorem decompose (X : Matrix (Fin r) E ℤ) (i j : E) :
    volume X = neither X i j + singlePart X i j + singlePart X j i + bothPart X i j := by
  rw [volume,gram_expansion]
  simp only [neither,singlePart,bothPart,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [hi,hj]

private theorem drop_one (X : Matrix (Fin r) E ℤ) (i j : E) :
    volume (X.updateCol i 0) = neither X i j + singlePart X j i := by
  rw [volume,gram_expansion,drop_bases]
  trans ∑ B ∈ (nonzeroBases X).filter (i ∉ ·), contribution X B
  · apply sum_congr rfl
    intro B h
    rw [contribution,contribution,minor_keep X (mem_filter.mp h).2]
  simp only [neither,singlePart,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [hi,hj]

private theorem drop_two (X : Matrix (Fin r) E ℤ) (i j : E) :
    volume ((X.updateCol i 0).updateCol j 0) = neither X i j := by
  rw [volume,gram_expansion,drop_bases,drop_bases,filter_filter,neither]
  apply sum_congr rfl
  intro B h
  obtain ⟨hi,hj⟩ := (mem_filter.mp h).2
  rw [contribution,contribution,minor_keep _ hj,minor_keep _ hi]

private theorem copy_volume (X : Matrix (Fin r) E ℤ) (hij : i ≠ j) :
    volume (X.updateCol i (X.col j)) = neither X i j + 2 * singlePart X j i := by
  let Y := X.updateCol i (X.col j)
  have both : bothPart Y i j = 0 := by
    apply sum_eq_zero
    intro B h
    obtain ⟨hb,hi,hj⟩ := mem_filter.mp h
    exact (no_duplicate_basis X hij B hb hi hj).elim
  have zero : Y.updateCol i 0 = X.updateCol i 0 := Matrix.updateCol_idem _ _ _ _
  have none : neither Y i j = neither X i j := by
    rw [← drop_two, zero, drop_two]
  have first := drop_one Y i j
  rw [zero,drop_one X i j,none] at first
  have second := drop_one Y j i
  have same : volume (Y.updateCol j 0) = volume (X.updateCol i 0) := by
    unfold Y volume
    rw [swap_gram X hij]
  rw [same,drop_one X i j,neither_flip Y j i,none] at second
  change volume Y = _
  rw [decompose Y i j,none,both]
  linarith only [first,second]


/-- The determinant test for actual matrix copies, in both directions. -/
theorem copy_comparison (X : Matrix (Fin r) E ℤ) (hij : i ≠ j) :
    ((X * X.transpose).det ≤
      (X.updateCol i (X.col j) * (X.updateCol i (X.col j)).transpose).det ∧
     (X * X.transpose).det ≤
      (X.updateCol j (X.col i) * (X.updateCol j (X.col i)).transpose).det) ↔
      bothPart X i j = 0 ∧ singlePart X i j = singlePart X j i := by
  have nn : 0 ≤ bothPart X i j := sum_nonneg (fun _ _ => sq_nonneg _)
  have cut : ((X * X.transpose).det ≤
      (X.updateCol i (X.col j) * (X.updateCol i (X.col j)).transpose).det ∧
     (X * X.transpose).det ≤
      (X.updateCol j (X.col i) * (X.updateCol j (X.col i)).transpose).det) ↔
      volume X ≤ volume (X.updateCol i (X.col j)) ∧ volume X ≤ volume (X.updateCol j (X.col i)) := by
    unfold volume
    exact_mod_cast Iff.rfl
  rw [cut, decompose X i j,copy_volume X hij,copy_volume X hij.symm,neither_flip X j i]
  constructor
  · rintro ⟨h,h'⟩
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    constructor <;> linarith

/-- Zero contribution of the joint terms excludes every basis containing
both labels. The copies then tie the original determinant exactly. -/
theorem copy_rigidity (X : Matrix (Fin r) E ℤ) (hij : i ≠ j)
    (h₁ : (X * X.transpose).det ≤
      (X.updateCol i (X.col j) * (X.updateCol i (X.col j)).transpose).det)
    (h₂ : (X * X.transpose).det ≤
      (X.updateCol j (X.col i) * (X.updateCol j (X.col i)).transpose).det) :
    (∀ B ∈ nonzeroBases X, i ∈ B → j ∉ B) ∧
    (X * X.transpose).det =
      (X.updateCol i (X.col j) * (X.updateCol i (X.col j)).transpose).det := by
  obtain ⟨zero,eq⟩ := (copy_comparison X hij).mp ⟨h₁,h₂⟩
  constructor
  · intro B hb hi hj
    have nonzero : (minor X B : ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hb).2
    have le : contribution X B ≤ bothPart X i j :=
      single_le_sum (f := contribution X) (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨hb,hi,hj⟩)
    exact (sq_pos_of_ne_zero nonzero).not_ge (le.trans_eq zero)
  · have h : volume X = volume (X.updateCol i (X.col j)) := by
      rw [decompose X i j,copy_volume X hij,eq,zero]
      ring
    unfold volume at h
    exact_mod_cast h

/-- When neither copy reduces squared covolume, the two columns agree
up to a sign. No nonvanishing hypothesis on the columns is necessary. -/
theorem sign_of_two_copies (X : Matrix (Fin r) E ℤ) (full : (over ℚ X).rank = r)
    (h₁ : (X * X.transpose).det ≤
      (X.updateCol i (X.col j) * (X.updateCol i (X.col j)).transpose).det)
    (h₂ : (X * X.transpose).det ≤
      (X.updateCol j (X.col i) * (X.updateCol j (X.col i)).transpose).det) :
    X.col i = X.col j ∨ X.col i = -X.col j := by
  by_cases hij : i = j
  · exact Or.inl (congrArg X.col hij)
  by_cases hi : X.col i = 0
  · by_cases hj : X.col j = 0
    · exact Or.inl (hi.trans hj.symm)
    obtain ⟨avoid,tie⟩ := copy_rigidity X (Ne.symm hij) h₂ h₁
    rcases Rigidity.sign_of_copy full hj avoid tie with a|a
    · exact Or.inl a.symm
    · exact Or.inr (by rw [a,neg_neg])
  · obtain ⟨avoid,tie⟩ := copy_rigidity X hij h₁ h₂
    exact Rigidity.sign_of_copy full hi avoid tie

end ForcedLatticeStages.Compression
