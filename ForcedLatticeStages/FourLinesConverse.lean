import ForcedLatticeStages.FourLines

/-!
# Every lattice in the four-line fiber comes from a plane

The standard basis on T is forced by the right indices. Deleting one of
these basis coordinates detects whether an S generator has zero in this
coordinate. This zero pattern and the order p² of the S subgroup suffice
to reconstruct the determinant presentation with a single set of lines.
-/

namespace ForcedLatticeStages.FourLines

open Harmonic FromLattice

variable {S T : Type} {p : ℕ} [Fact p.Prime] {s : S → Fin 4} {t : T → Fin 4}
    {u : S → ZMod p} {v : T → ZMod p} {x : Quad (ZMod p)}
    {M : AddSubgroup ((S → ℤ) × (T → ℤ))}

section Coordinates
variable [Fintype S] [Finite T]

/-- Every realization has the prescribed standard basis on the right. -/
theorem right_basis (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (ok : Fits (table s t u v x) M) :
    ∃ e : ((S → ℤ) × (T → ℤ)) ⧸ M ≃+ (T → ZMod p),
      e.toAddMonoidHom.comp (b M) = reduce T p := by
  have hr : Function.Surjective (reduce T p) := by
    intro w
    choose z hz using fun i => ZMod.intCast_surjective (w i)
    exact ⟨z,funext hz⟩
  have hk : (reduce T p).ker ≤ (b M).ker := by
    intro w hw
    obtain ⟨z, rfl⟩ := reduce_zero hw
    rw [AddMonoidHom.mem_ker, map_nsmul, killed_by_prime hu hv h ok]
  let f := (reduce T p).liftOfSurjective hr ⟨b M,hk⟩
  have he (z) : f (reduce T p z) = b M z :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨z,rfl⟩ := right_surjective hu hv h ok w
    exact ⟨_,he z⟩
  have hb : Function.Bijective f := hf.bijective_of_nat_card_le (by
    rw [Nat.card_fun, Nat.card_zmod, full_card hu hv h ok])
  let e := AddEquiv.ofBijective f hb
  refine ⟨e.symm, AddMonoidHom.ext fun z => ?_⟩
  change e.symm (b M z) = reduce T p z
  exact e.symm_apply_eq.mpr (he z).symm

theorem coordinate_model (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (ok : Fits (table s t u v x) M) :
    ∃ W : (S → ℤ) →+ (T → ZMod p), M = (W.coprod (reduce T p)).ker ∧ Nat.card W.range = p ^ 2 := by
  obtain ⟨e,he⟩ := right_basis hu hv h ok
  refine ⟨e.toAddMonoidHom.comp (a M), ?_, ?_⟩
  · rw [← he]
    refine ((AddMonoidHom.ker_comp_of_injective ((a M).coprod (b M)) e.toAddMonoidHom
      e.injective).trans (kernel M)).symm.trans ?_
    congr 1
    ext1 z
    simp only [AddMonoidHom.coprod_apply, AddMonoidHom.comp_apply, map_add]
  · have hc := common_card hu hv h hs ht ok
    unfold common at hc
    rw [AddMonoidHom.range_eq_top.mpr (right_surjective hu hv h ok), inf_top_eq] at hc
    rw [AddMonoidHom.range_comp, AddSubgroup.card_map_of_injective e.injective, hc]



end Coordinates

noncomputable def axis (i : S) : S → ℤ := by
  classical
  exact Pi.single i 1

theorem axis_mem (i : S) : axis i ∈ axes ({i} : Set S) := by
  classical
  exact fun _ hj => Pi.single_eq_of_ne hj _

theorem axis_multiple {i : S} {w : S → ℤ} (hw : w ∈ axes ({i} : Set S)) :
    w = w i • axis i := by
  classical
  funext k
  by_cases hk : k = i
  · subst k
    simp [axis]
  · rw [hw k hk, Pi.smul_apply, show axis i k = 0 from axis_mem i k hk, smul_zero]

theorem singleton_delta [Fintype S] (s : S → Fin 4) (t : T → Fin 4) (i : S) (j : T) :
    delta s t {i} {j}ᶜ = if s i = t j then 0 else 1 := by
  by_cases hh : s i = t j <;> simp [delta, hh]

/-- A probe adding one left generator to all but one right coordinate
detects precisely the zero pattern, for every realization. -/
theorem incidence [Fintype S] [Finite T]
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (ok : Fits (table s t u v x) M) {W : (S → ℤ) →+ (T → ZMod p)}
    (hw : M = (W.coprod (reduce T p)).ker) (i : S) (j : T) :
    W (axis i) j = 0 ↔ s i = t j := by
  let B : Set T := {j}ᶜ
  let L := (axes ({i} : Set S)).map W
  let R := supported p B
  have hc : Nat.card ↥(L ⊔ R) =
      p ^ (Nat.card B + (if s i = t j then 0 else 1)) := by
    have e := reading_of_fits hu hv h ok {i} {j}ᶜ
    rw [hw, AddSubgroup.relIndex_ker, image_prod, singleton_delta] at e
    exact e
  have hR : Nat.card R = p ^ Nat.card B := supported_card _
  have mem (z : T → ZMod p) : z ∈ R ↔ z j = 0 := by
    simp [R, B, mem_supported]
  constructor
  · intro hn
    have le : L ≤ R := by
      rintro _ ⟨z,hz,rfl⟩
      rw [axis_multiple hz, map_zsmul]
      exact R.zsmul_mem ((mem _).mpr hn) _
    by_contra hne
    rw [sup_of_le_right le, hR, ite_eq_right hne, pow_succ] at hc
    have hp := Fact.out (p := p.Prime)
    exact (ne_of_lt (by simpa using
      Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos (Nat.card B)))) hc
  · intro he
    rw [ite_eq_left he, add_zero] at hc
    have hle : L ≤ R := sup_eq_right.mp
      (AddSubgroup.eq_of_le_of_card_ge le_sup_right (hc.trans hR.symm).le).symm
    exact (mem _).mp (hle ⟨_, axis_mem i,rfl⟩)



/-- Scalar multiples over the prime field remain in any additive image. -/
private theorem mem_scaled (W : (S → ℤ) →+ (T → ZMod p)) (c : ZMod p) (z : S → ℤ) :
    c • W z ∈ W.range := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective c
  refine ⟨n • z, ?_⟩
  rw [map_zsmul]
  ext j
  rw [Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]

/-- Two left columns with different labels are independent, as is seen
by testing the right coordinates of those same labels. Counting then
gives a basis of the entire left image. -/
theorem plane_factorization [Finite T] {W : (S → ℤ) →+ (T → ZMod p)}
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (hc : Nat.card W.range = p ^ 2)
    (hz : ∀ i j, W (axis i) j = 0 ↔ s i = t j) :
    ∃ (z : S → ZMod p × ZMod p) (q : T → ZMod p × ZMod p),
      ∀ i j, W (axis i) j = det (z i) (q j) := by
  obtain ⟨i₀, hi₀⟩ := hs 0
  obtain ⟨i₁, hi₁⟩ := hs 1
  obtain ⟨j₀, hj₀⟩ := ht 0
  obtain ⟨j₁, hj₁⟩ := ht 1
  let a₀ := W (axis i₀)
  let a₁ := W (axis i₁)
  have h₀₀ : a₀ j₀ = 0 := (hz _ _).mpr (hi₀.trans hj₀.symm)
  have h₁₁ : a₁ j₁ = 0 := (hz _ _).mpr (hi₁.trans hj₁.symm)
  have h₀₁ : a₀ j₁ ≠ 0 := (hz _ _).not.mpr (by rw [hi₀,hj₁]; decide)
  have h₁₀ : a₁ j₀ ≠ 0 := (hz _ _).not.mpr (by rw [hi₁,hj₀]; decide)
  let f : ZMod p × ZMod p → W.range := fun c =>
    ⟨c.1 • a₀ + c.2 • a₁, W.range.add_mem (mem_scaled _ _ _) (mem_scaled _ _ _)⟩
  have hf : Function.Injective f := by
    intro c d he
    have e (j) : c.1 * a₀ j + c.2 * a₁ j = d.1 * a₀ j + d.2 * a₁ j :=
      congrFun (congrArg Subtype.val he) j
    apply Prod.ext
    · apply (mul_left_inj' h₀₁).mp
      simpa only [h₁₁, mul_zero, add_zero] using e j₁
    · apply (mul_left_inj' h₁₀).mp
      simpa only [h₀₀, mul_zero, zero_add] using e j₀
  have he := hf.bijective_of_nat_card_le (by rw [hc, Nat.card_prod, Nat.card_zmod, pow_two])
  choose z hz' using fun i => he.2 ⟨W (axis i),axis i,rfl⟩
  refine ⟨z,fun j => (-a₁ j,a₀ j),fun i j => ?_⟩
  have e : (z i).1 * a₀ j + (z i).2 * a₁ j = W (axis i) j :=
    congrFun (congrArg Subtype.val (hz' i)) j
  rw [← e]
  simp [det]



section Shared
variable {K : Type} [Field K]

private theorem parallel {a b : K × K} (ha : a ≠ 0) (hb : b ≠ 0) (hd : det a b = 0) :
    ∃ c : K, c ≠ 0 ∧ a = c • b := by
  suffices ∃ c : K, a = c • b by
    obtain ⟨c,hc⟩ := this
    exact ⟨c,fun h => ha (hc.trans (by rw [h,zero_smul])),hc⟩
  have he := sub_eq_zero.mp hd
  by_cases h : b.1 = 0
  · have hb' : b.2 ≠ 0 := fun h' => hb (Prod.ext h h')
    rw [h, mul_zero] at he
    have ha' := (mul_eq_zero.mp he).resolve_right hb'
    refine ⟨a.2 / b.2, Prod.ext ?_ ?_⟩
    · simp [h, ha']
    · exact (div_mul_cancel₀ _ hb').symm
  · refine ⟨a.1 / b.1, Prod.ext (div_mul_cancel₀ _ h).symm ?_⟩
    change a.2 = a.1 / b.1 * b.2
    rw [div_mul_eq_mul_div, he, mul_div_cancel_right₀ _ h]

private theorem det_scale (a b : K) (z w : K × K) :
    det (a • z) (b • w) = b * (a * det z w) := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The diagonal incidence pattern identifies the two lists of lines,
leaving only an arbitrary nonzero scalar on each occurrence. -/
theorem shared_lines {z : S → K × K} {q : T → K × K}
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (hz : ∀ i j, det (z i) (q j) = 0 ↔ s i = t j) :
    ∃ (u : S → K) (v : T → K) (x : Quad K),
      (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ Distinct x ∧
      (∀ i, z i = u i • point x (s i)) ∧ ∀ j, q j = v j • point x (t j) := by
  have nz (i) : z i ≠ 0 := by
    obtain ⟨k,hk⟩ := exists_ne (s i)
    obtain ⟨j,rfl⟩ := ht k
    intro he
    exact hk ((hz i j).mp (by simp [he,det])).symm
  have nq (j) : q j ≠ 0 := by
    obtain ⟨k,hk⟩ := exists_ne (t j)
    obtain ⟨i,rfl⟩ := hs k
    intro he
    exact hk ((hz i j).mp (by simp [he,det]))
  choose l hl using hs
  let x : Quad K := ⟨z (l 0), z (l 1), z (l 2), z (l 3)⟩
  have hx (k) : point x k = z (l k) := by fin_cases k <;> rfl
  have nx (k) : point x k ≠ 0 := hx k ▸ nz _
  have right (j) : ∃ c : K, c ≠ 0 ∧ q j = c • point x (t j) := by
    apply parallel (nq j) (nx _)
    rw [hx, det_flip _ (q j), (hz _ j).mpr (hl _), neg_zero]
  choose v nv hv using right
  have tests (i j) : det (z i) (point x (t j)) = 0 ↔ s i = t j := by
    rw [← hz, hv j]
    have hh := det_scale 1 (v j) (z i) (point x (t j))
    rw [one_smul, one_mul] at hh
    rw [hh, mul_eq_zero, or_iff_right (nv j)]
  have he (i k) : det (z i) (point x k) = 0 ↔ s i = k := by
    obtain ⟨j,rfl⟩ := ht k
    exact tests i j
  have left (i) : ∃ c : K, c ≠ 0 ∧ z i = c • point x (s i) :=
    parallel (nz i) (nx _) ((he i (s i)).mpr rfl)
  choose u nu hu using left
  have distinct (a b : Fin 4) (hne : a ≠ b) : det (point x a) (point x b) ≠ 0 := by
    rw [hx a, ne_eq, he, hl]
    exact hne
  exact ⟨u,v,x,nu,nv,⟨distinct 0 1 (by decide), distinct 0 2 (by decide),
    distinct 0 3 (by decide), distinct 1 2 (by decide), distinct 1 3 (by decide),
    distinct 2 3 (by decide)⟩,hu,hv⟩

end Shared



variable [Fintype S]

private theorem axes_ext {G : Type} [AddCommGroup G] {f g : (S → ℤ) →+ G}
    (h : ∀ i, f (axis i) = g (axis i)) : f = g := by
  classical
  apply AddMonoidHom.ext
  intro w
  rw [← Finset.univ_sum_single w, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hw : Pi.single i (w i) ∈ axes ({i} : Set S) := fun _ h => Pi.single_eq_of_ne h _
  rw [axis_multiple hw, map_zsmul, map_zsmul, h]

theorem columns_axis (s : S → Fin 4) (u : S → ZMod p) (x : Quad (ZMod p)) (i : S) :
    columns s u x (axis i) = u i • point x (s i) := by
  classical
  change (∑ j, ((axis i j : ZMod p) * u j) • point x (s j)) = _
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ hj
    rw [axis_mem i j hj, Int.cast_zero, zero_mul, zero_smul]
  · simp

variable [Finite T]

/-- Every realization has the determinant presentation of §8. The
directions need not be the same as those of the reference lattice. -/
theorem realization (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (ok : Fits (table s t u v x) M) :
    ∃ (u' : S → ZMod p) (v' : T → ZMod p) (x' : Quad (ZMod p)),
      (∀ i, u' i ≠ 0) ∧ (∀ j, v' j ≠ 0) ∧ Distinct x' ∧ M = lattice s t u' v' x' := by
  obtain ⟨W,hw,hc⟩ := coordinate_model hu hv h hs ht ok
  have hz := incidence hu hv h ok hw
  obtain ⟨z,q,hq⟩ := plane_factorization hs ht hc hz
  have he (i j) : det (z i) (q j) = 0 ↔ s i = t j := by rw [← hq, hz]
  obtain ⟨u',v',x',hu',hv',h',hz',hq'⟩ := shared_lines hs ht he
  refine ⟨u',v',x',hu',hv',h',?_⟩
  have hw' : W = (tests t v' x').comp (columns s u' x') := by
    apply axes_ext
    intro i
    funext j
    rw [hq, hz', hq', det_scale, AddMonoidHom.comp_apply, columns_axis]
    change _ = v' j * det (u' i • point x' (s i)) (point x' (t j))
    have hh := det_scale (u' i) 1 (point x' (s i)) (point x' (t j))
    rw [one_smul, one_mul] at hh
    rw [hh]
  rw [hw, hw']
  rfl

/-- Exact, two-way classification of the labeled fiber in arbitrary
positive class multiplicities, with independent rescaling on both sides. -/
theorem fits_iff (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (hs : Function.Surjective s) (ht : Function.Surjective t) :
    Fits (table s t u v x) M ↔
      ∃ (u' : S → ZMod p) (v' : T → ZMod p) (x' : Quad (ZMod p)),
        (∀ i, u' i ≠ 0) ∧ (∀ j, v' j ≠ 0) ∧ Distinct x' ∧ M = lattice s t u' v' x' := by
  refine ⟨realization hu hv h hs ht, ?_⟩
  rintro ⟨u',v',x',hu',hv',h',rfl⟩
  exact fits hu hv h hu' hv' h'


end ForcedLatticeStages.FourLines
