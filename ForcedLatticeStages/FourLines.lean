import ForcedLatticeStages.Coordinates
import ForcedLatticeStages.Harmonic
import ForcedLatticeStages.Cyclic
import Mathlib.Tactic.FinCases

/-!
# Lattices with four shared lines (Theorem 7, forward construction)

The `S` columns have an arbitrary nonzero scaling on each occurrence of
each direction. The `T` coordinates evaluate determinants against the
same four directions, with their own independent nonzero scalings.
The main calculation counts the image of every labeled probe in the
finite quotient, including probes on just one side of the cut.
-/

namespace ForcedLatticeStages.FourLines

open Harmonic

section Plane

variable {K : Type} [Field K]

def point (x : Quad K) : Fin 4 → K × K :=
  Fin.cases x.a (Fin.cases x.b (Fin.cases x.c (fun _ => x.d)))

theorem det_ne {x : Quad K} (h : Distinct x) {i j : Fin 4} (hij : i ≠ j) :
    det (point x i) (point x j) ≠ 0 := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
  have flip {w z : K × K} (hw : det w z ≠ 0) : det z w ≠ 0 := by
    rw [det_flip w z]
    exact neg_ne_zero.mpr hw
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact hab | exact hac | exact had | exact hbc | exact hbd |
      exact hcd | exact flip hab | exact flip hac | exact flip had | exact flip hbc |
      exact flip hbd | exact flip hcd

private theorem det_smul (c : K) (w z : K × K) :
    det (c • w) z = c * det w z := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem cramer (u v z : K × K) :
    det z v • u + det u z • v = det u v • z := by
  ext <;> simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

private theorem span_pair {u v : K × K} (h : det u v ≠ 0) (z : K × K) :
    ∃ c d : K, c • u + d • v = z := by
  refine ⟨(det u v)⁻¹ * det z v, (det u v)⁻¹ * det u z, ?_⟩
  rw [mul_smul, mul_smul, ← smul_add, cramer, inv_smul_smul₀ h]

private theorem det_zero_pair {u v z : K × K} (h : det u v ≠ 0)
    (hu : det z u = 0) (hv : det z v = 0) : z = 0 := by
  have he := cramer u v z
  rw [det_flip z u, hu, hv, neg_zero, zero_smul, zero_smul, add_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left h

end Plane

variable {S T : Type} {p : ℕ} [Fact p.Prime]

def supported (p : ℕ) (B : Set T) : AddSubgroup (T → ZMod p) :=
  (axes B).map (reduce T p)

theorem mem_supported {B : Set T} {z : T → ZMod p} :
    z ∈ supported p B ↔ ∀ i, i ∉ B → z i = 0 := by
  classical
  constructor
  · rintro ⟨w, hw, rfl⟩ i hi
    change (w i : ZMod p) = 0
    rw [hw i hi, Int.cast_zero]
  · intro hz
    refine ⟨fun i => if i ∈ B then (z i).cast else (0 : ℤ), ?_, ?_⟩
    · intro i hi
      exact ite_eq_right hi
    · funext i
      change ((↑(if i ∈ B then (z i).cast else (0 : ℤ)) : ZMod p)) = z i
      by_cases hi : i ∈ B
      · rw [ite_eq_left hi, ZMod.intCast_zmod_cast]
      · rw [ite_eq_right hi, Int.cast_zero, hz i hi]

theorem supported_card [Finite T] (B : Set T) :
    Nat.card (supported p B) = p ^ Nat.card B := by
  classical
  have e : Nat.card (supported p B) = Nat.card (B → ZMod p) := by
    apply Nat.card_eq_of_bijective (fun z i => z.val i.val)
    constructor
    · intro z w he
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ B
      · exact congrFun he ⟨i,hi⟩
      · rw [mem_supported.mp z.property i hi, mem_supported.mp w.property i hi]
    · intro z
      refine ⟨⟨fun i => if hi : i ∈ B then z ⟨i,hi⟩ else 0, ?_⟩, ?_⟩
      · apply mem_supported.mpr
        exact fun _ hi => dite_eq_right hi
      · funext i
        exact dite_eq_left i.property
  rw [e, Nat.card_fun, Nat.card_zmod]

/-- Each right coordinate is a determinant test with the prescribed kernel line. -/
def tests (t : T → Fin 4) (v : T → ZMod p) (x : Quad (ZMod p)) :
    ZMod p × ZMod p →+ (T → ZMod p) where
  toFun z j := v j * det z (point x (t j))
  map_zero' := by ext; simp [det]
  map_add' a b := by ext; simp [det]; ring

noncomputable def outside (t : T → Fin 4) (v : T → ZMod p) (x : Quad (ZMod p)) (B : Set T) :=
  (QuotientAddGroup.mk' (supported p B)).comp (tests t v x)

variable [Fintype S]

def columns (s : S → Fin 4) (u : S → ZMod p) (x : Quad (ZMod p)) :
    (S → ℤ) →+ ZMod p × ZMod p where
  toFun w := ∑ i, ((w i : ZMod p) * u i) • point x (s i)
  map_zero' := by simp
  map_add' a b := by simp [add_mul, add_smul, Finset.sum_add_distrib]

/-- The sublattice is the kernel of the plane columns and the standard T basis. -/
def lattice (s : S → Fin 4) (t : T → Fin 4) (u : S → ZMod p) (v : T → ZMod p)
    (x : Quad (ZMod p)) : AddSubgroup ((S → ℤ) × (T → ℤ)) :=
  (((tests t v x).comp (columns s u x)).coprod (reduce T p)).ker


variable {s : S → Fin 4} {t : T → Fin 4} {u : S → ZMod p} {v : T → ZMod p}
    {x : Quad (ZMod p)} {A : Set S} {B : Set T}

/-- Each label present on the left supplies its entire line. -/
theorem line_mem (x : Quad (ZMod p)) (s : S → Fin 4)
    (hu : ∀ i, u i ≠ 0) {i : S} (hi : i ∈ A) (c : ZMod p) :
    c • point x (s i) ∈ (axes A).map (columns s u x) := by
  classical
  obtain ⟨w, hw⟩ := ZMod.intCast_surjective (c / u i)
  refine ⟨fun j => if j = i then w else 0, ?_, ?_⟩
  · intro j hj
    exact ite_eq_right (show j ≠ i by rintro rfl; exact hj hi)
  · change (∑ j, ((↑(if j = i then w else 0) : ZMod p) * u j) • point x (s j)) = _
    rw [Finset.sum_eq_single i, ite_eq_left rfl, hw, div_mul_cancel₀ _ (hu i)]
    · intro j _ hj
      rw [ite_eq_right hj, Int.cast_zero, zero_mul, zero_smul]
    · simp

/-- Two distinct labels supply the full plane. -/
theorem plane_eq (hu : ∀ i, u i ≠ 0) (h : Distinct x)
    (hs : ∃ i ∈ A, ∃ k ∈ A, s i ≠ s k) :
    (axes A).map (columns s u x) = ⊤ := by
  obtain ⟨i, hi, k, hk, hne⟩ := hs
  apply top_unique
  intro z _
  obtain ⟨c,d,rfl⟩ := span_pair (det_ne h hne) z
  exact AddSubgroup.add_mem _ (line_mem x s hu hi c) (line_mem x s hu hk d)

/-- Equality of tests modulo the selected right coordinates. -/
theorem outside_eq (t : T → Fin 4) (x : Quad (ZMod p)) (B : Set T)
    (hv : ∀ j, v j ≠ 0) (z w : ZMod p × ZMod p) :
    outside t v x B z = outside t v x B w ↔
      ∀ j, j ∉ B → det z (point x (t j)) = det w (point x (t j)) := by
  unfold outside
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem, mem_supported]
  simp only [Pi.sub_apply, sub_eq_zero, tests, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact forall_congr' fun j => imp_congr_right fun _ => mul_right_inj' (hv j)

theorem outside_injective (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (ht : ∃ j ∉ B, ∃ k ∉ B, t j ≠ t k) : Function.Injective (outside t v x B) := by
  obtain ⟨j, hj, k, hk, hne⟩ := ht
  intro z w he
  have hh : outside t v x B (z - w) = outside t v x B 0 := by
    rw [map_sub, he, sub_self, map_zero]
  have e := (outside_eq t x B hv _ _).mp hh
  apply sub_eq_zero.mp
  apply det_zero_pair (det_ne h hne)
  · rw [e j hj]; simp [det]
  · rw [e k hk]; simp [det]



private def spanLine (z : ZMod p × ZMod p) : ZMod p →+ ZMod p × ZMod p where
  toFun c := c • z
  map_zero' := zero_smul _ _
  map_add' c d := add_smul c d z

private theorem column_bound (s : S → Fin 4) (u : S → ZMod p) (x : Quad (ZMod p))
    {i : S} (hi : i ∈ A) (hs : ¬∃ k ∈ A, ∃ l ∈ A, s k ≠ s l) :
    (axes A).map (columns s u x) ≤ (spanLine (point x (s i))).range := by
  rintro _ ⟨z,hz,rfl⟩
  change (∑ k, ((z k : ZMod p) * u k) • point x (s k)) ∈ _
  apply AddSubgroup.sum_mem
  intro k _
  by_cases hk : k ∈ A
  · have he : s k = s i := by
      by_contra hne
      exact hs ⟨k, hk, i, hi, hne⟩
    rw [he]
    exact ⟨_,rfl⟩
  · rw [hz k hk, Int.cast_zero, zero_mul, zero_smul]
    exact AddSubgroup.zero_mem _

private theorem projection_one (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (cross : ∃ i ∈ A, ∃ j ∉ B, s i ≠ t j)
    (small : ¬ ((∃ i ∈ A, ∃ k ∈ A, s i ≠ s k) ∧ (∃ j ∉ B, ∃ k ∉ B, t j ≠ t k))) :
    Nat.card (((axes A).map (columns s u x)).map (outside t v x B)) = p := by
  obtain ⟨i,hi,j,hj,hij⟩ := cross
  let U := ((axes A).map (columns s u x)).map (outside t v x B)
  let f : ZMod p → U := fun c =>
    ⟨outside t v x B (c • point x (s i)), ⟨_, line_mem x s hu hi c,rfl⟩⟩
  refine (Nat.card_eq_of_bijective f ?_).symm.trans (Nat.card_zmod _)
  constructor
  · intro c d he
    have e := (outside_eq t x B hv (c • point x (s i)) (d • point x (s i))).mp
      (congrArg Subtype.val he) j hj
    rw [det_smul, det_smul] at e
    exact (mul_left_inj' (det_ne h hij)).mp e
  · rintro ⟨_, z, hz, rfl⟩
    by_cases hs : ∃ i ∈ A, ∃ k ∈ A, s i ≠ s k
    · refine ⟨det z (point x (t j)) / det (point x (s i)) (point x (t j)), Subtype.ext ?_⟩
      apply (outside_eq t x B hv _ _).mpr
      intro k hk
      have he : t k = t j := by
        by_contra hne
        exact small ⟨hs, k, hk, j, hj, hne⟩
      rw [he, det_smul, div_mul_cancel₀ _ (det_ne h hij)]
    · obtain ⟨c, rfl⟩ := column_bound s u x hi hs hz
      exact ⟨c,rfl⟩

private theorem projection_zero (u : S → ZMod p) (x : Quad (ZMod p))
    (hv : ∀ j, v j ≠ 0) (nc : ¬ ∃ i ∈ A, ∃ j ∉ B, s i ≠ t j) :
    ((axes A).map (columns s u x)).map (outside t v x B) = ⊥ := by
  apply bot_unique
  apply AddSubgroup.map_le_iff_le_comap.mpr
  change (axes A).map (columns s u x) ≤ (outside t v x B).ker
  rintro _ ⟨z,hz,rfl⟩
  change (∑ k, ((z k : ZMod p) * u k) • point x (s k)) ∈ _
  apply AddSubgroup.sum_mem
  intro k _
  by_cases hk : k ∈ A
  · rw [AddMonoidHom.mem_ker, ← map_zero (outside t v x B), outside_eq t x B hv]
    intro j hj
    have he : s k = t j := by
      by_contra hne
      exact nc ⟨k,hk,j,hj,hne⟩
    rw [he, det_smul]
    simp [det, mul_comm]
  · rw [hz k hk, Int.cast_zero, zero_mul, zero_smul]
    exact AddSubgroup.zero_mem _

/-- The extra exponent in a probe is two for two independent directions
on each side, one for a nonzero remaining test, and zero otherwise. -/
noncomputable def delta (s : S → Fin 4) (t : T → Fin 4) (A : Set S) (B : Set T) : ℕ := by
  classical
  exact if (∃ i ∈ A, ∃ k ∈ A, s i ≠ s k) ∧ (∃ j ∉ B, ∃ k ∉ B, t j ≠ t k) then 2
    else if ∃ i ∈ A, ∃ j ∉ B, s i ≠ t j then 1 else 0

theorem projection_card (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (s : S → Fin 4) (t : T → Fin 4) (A : Set S) (B : Set T) :
    Nat.card (((axes A).map (columns s u x)).map (outside t v x B)) = p ^ delta s t A B := by
  unfold delta
  split
  · next h2 =>
      rw [plane_eq hu h h2.1, AddSubgroup.card_map_of_injective (outside_injective hv h h2.2),
        AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod, pow_two]
  · next small =>
      split
      · next cross => rw [projection_one hu hv h cross small, pow_one]
      · next nc => rw [projection_zero u x hv nc, AddSubgroup.card_bot, pow_zero]



private theorem sum_card_quotient {G : Type} [AddCommGroup G] (A K : AddSubgroup G) :
    Nat.card ↥(A ⊔ K) = Nat.card K * Nat.card (A.map (QuotientAddGroup.mk' K)) := by
  rw [← K.relIndex_mul_card (A ⊔ K), AddSubgroup.relIndex_sup_right, inf_of_le_left le_sup_right,
    mul_comm, ← AddSubgroup.relIndex_ker, QuotientAddGroup.ker_mk']

variable [Finite T]

/-- Every coordinate index depends only on the two label maps and the prime. -/
theorem reading (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (A : Set S) (B : Set T) :
    (lattice s t u v x).relIndex ((axes A).prod (axes B)) =
      p ^ (Nat.card B + delta s t A B) := by
  unfold lattice
  rw [AddSubgroup.relIndex_ker, image_prod, sum_card_quotient, pow_add,
    ← AddSubgroup.map_map (axes A), AddSubgroup.map_map ((axes A).map (columns s u x))]
  exact congrArg₂ (· * ·) (supported_card B) (projection_card hu hv h s t A B)

/-- Fix a reference configuration to specify all coordinate readings.
Only `axes` probes are observed, even though `Table.n` is a total function. -/
noncomputable def table (s : S → Fin 4) (t : T → Fin 4) (u : S → ZMod p) (v : T → ZMod p)
    (x : Quad (ZMod p)) : Table (S → ℤ) (T → ℤ) where
  lhs := coordinateProbes S
  rhs := coordinateProbes T
  n A B := (lattice s t u v x).relIndex (A.prod B)

/-- All nondegenerate configurations are finite-index and have identical
observations, independent of both rescalings and the cross-ratio. -/
theorem fits {u' : S → ZMod p} {v' : T → ZMod p} {x' : Quad (ZMod p)}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (hu' : ∀ i, u' i ≠ 0) (hv' : ∀ j, v' j ≠ 0) (h' : Distinct x') :
    Fits (table s t u v x) (lattice s t u' v' x') := by
  constructor
  · exact Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange
      (((tests t v' x').comp (columns s u' x')).coprod (reduce T p))).injective
  · rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    exact (reading hu' hv' h' A B).trans (reading hu hv h A B).symm



variable {M : AddSubgroup ((S → ℤ) × (T → ℤ))}

/-- All members of the fiber have the specified extra exponents. -/
theorem reading_of_fits (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (ok : Fits (table s t u v x) M) (A : Set S) (B : Set T) :
    M.relIndex ((axes A).prod (axes B)) = p ^ (Nat.card B + delta s t A B) :=
  (ok.reads _ _ ⟨A,rfl⟩ ⟨B,rfl⟩).trans (reading hu hv h A B)

theorem right_card (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (ok : Fits (table s t u v x) M) (B : Set T) :
    Nat.card ((axes B).map (FromLattice.b M)) = p ^ Nat.card B := by
  have e := reading_of_fits hu hv h ok ∅ B
  rw [axes_empty, FromLattice.read, AddSubgroup.map_bot, bot_sup_eq] at e
  simpa [delta] using e

theorem full_card (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (ok : Fits (table s t u v x) M) :
    Nat.card (((S → ℤ) × (T → ℤ)) ⧸ M) = p ^ Nat.card T := by
  have e := reading_of_fits hu hv h ok Set.univ Set.univ
  have ht : (⊤ : AddSubgroup (S → ℤ)).prod (⊤ : AddSubgroup (T → ℤ)) = ⊤ := by
    ext z
    simp
  rw [axes_full, axes_full, ht, AddSubgroup.relIndex_top_right, AddSubgroup.index_eq_card] at e
  simpa [delta, Nat.card_univ] using e

/-- The right coordinates already generate the full quotient. -/
theorem right_surjective (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (ok : Fits (table s t u v x) M) : Function.Surjective (FromLattice.b M) := by
  have := ok.finite
  apply AddMonoidHom.range_eq_top.mp
  apply AddSubgroup.eq_top_of_card_eq
  have e := right_card hu hv h ok Set.univ
  rw [axes_full, ← AddMonoidHom.range_eq_map, Nat.card_univ] at e
  exact e.trans (full_card hu hv h ok).symm

/-- Singleton readings and generation force exponent dividing p
throughout the fiber, without assuming the determinant construction. -/
theorem killed_by_prime (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (ok : Fits (table s t u v x) M) (q : ((S → ℤ) × (T → ℤ)) ⧸ M) :
    p • q = 0 := by
  classical
  let _ := Fintype.ofFinite T
  obtain ⟨z,rfl⟩ := right_surjective hu hv h ok q
  rw [← Finset.univ_sum_single z, map_sum]
  change nsmulAddMonoidHom p (∑ i, FromLattice.b M (Pi.single i (z i))) = _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  let H := (axes ({i} : Set T)).map (FromLattice.b M)
  have hc : Nat.card H = p := by
    unfold H
    rw [right_card hu hv h ok, Nat.card_coe_set_eq,
      Set.ncard_singleton, pow_one]
  let w : H := ⟨FromLattice.b M (Pi.single i (z i)), ⟨_, ?_, rfl⟩⟩
  · have hw : p • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_natCard w).trans (dvd_of_eq hc))
    exact congrArg Subtype.val hw
  · exact fun _ hj => Pi.single_eq_of_ne hj _

private theorem two_labels {I : Type} {f : I → Fin 4} (hf : Function.Surjective f) :
    ∃ i j, f i ≠ f j := by
  obtain ⟨i,hi⟩ := hf 0
  obtain ⟨j,hj⟩ := hf 1
  exact ⟨i,j, by rw [hi,hj]; decide⟩

theorem common_card (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (ok : Fits (table s t u v x) M) : Nat.card (FromLattice.common M) = p ^ 2 := by
  have e := reading_of_fits hu hv h ok Set.univ ∅
  rw [axes_full, axes_empty, FromLattice.read, AddSubgroup.map_bot, sup_bot_eq,
    ← AddMonoidHom.range_eq_map] at e
  unfold FromLattice.common
  rw [AddMonoidHom.range_eq_top.mpr (right_surjective hu hv h ok), inf_top_eq, e]
  simp [delta, two_labels hs, two_labels ht]

/-- Every realization of this table has a noncyclic common subgroup:
its order is p² and every element is killed by p. -/
theorem noncyclic (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (h : Distinct x)
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (ok : Fits (table s t u v x) M) : ¬ IsAddCyclic (FromLattice.common M) := by
  intro hc
  have hp := Fact.out (p := p.Prime)
  have hd : AddMonoid.exponent (FromLattice.common M) ∣ p :=
    AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun q =>
      Subtype.ext (killed_by_prime hu hv h ok q.val)
  rw [IsAddCyclic.exponent_eq_card, common_card hu hv h hs ht ok, pow_two] at hd
  have hlt : p < p * p := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hp.pos
  exact hlt.not_ge (Nat.le_of_dvd hp.pos hd)


end ForcedLatticeStages.FourLines
