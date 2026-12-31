import ForcedLatticeStages.Observations
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Squarefree.Basic

/-!
# Cyclic common subgroups and the squarefree test (Corollary 2)

The mixed count in a cyclic group is the gcd of the two trace orders.
Even if the ambient groups vary, both orders are read from the table.
A single cyclic witness therefore suffices for freely combining all
locally valid sides whose marks are cyclic.
-/

namespace ForcedLatticeStages

section Groups
variable {H : Type*} [AddCommGroup H] [Finite H]

/-- Every finite abelian group of squarefree order is cyclic. Cauchy's
theorem rules out a nontrivial cofactor in the exponent bound. -/
theorem cyclic_of_squarefree (sq : Squarefree (Nat.card H)) : IsAddCyclic H := by
  apply IsAddCyclic.of_exponent_eq_card
  obtain ⟨k, hk⟩ := AddGroup.exponent_dvd_nat_card (G := H)
  by_cases hk' : k = 1
  · rw [hk, hk', mul_one]
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk'
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ Nat.card H := hk.symm ▸ (dvd_mul_of_dvd_right hpk (AddMonoid.exponent H))
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hpn
  have hpe : p ∣ AddMonoid.exponent H := hx ▸ AddMonoid.addOrder_dvd_exponent x
  exact False.elim ((Nat.prime_iff.mp hp).not_isUnit
    (sq p (hk.symm ▸ Nat.mul_dvd_mul hpe hpk)))

/-- The order of the intersection of two subgroups of a finite cyclic group. -/
theorem cyclic_intersection [IsAddCyclic H] (A B : AddSubgroup H) :
    Nat.card ↥(A ⊓ B) = Nat.gcd (Nat.card A) (Nat.card B) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (AddSubgroup.card_dvd_of_le inf_le_left)
      (AddSubgroup.card_dvd_of_le inf_le_right)
  let d := Nat.gcd (Nat.card A) (Nat.card B)
  let D := (nsmulAddMonoidHom d : H →+ H).ker
  have hd : Nat.card D = d :=
    (IsAddCyclic.card_nsmulAddMonoidHom_ker H d).trans
      (Nat.gcd_eq_right ((Nat.gcd_dvd_left _ _).trans A.card_addSubgroup_dvd_card))
  have hle : D ≤ A ⊓ B :=
    le_inf (IsAddCyclic.addSubgroup_le_iff_card_dvd.mpr (hd.symm ▸ Nat.gcd_dvd_left _ _))
      (IsAddCyclic.addSubgroup_le_iff_card_dvd.mpr (hd.symm ▸ Nat.gcd_dvd_right _ _))
  change d ∣ Nat.card ↥(A ⊓ B)
  exact hd ▸ AddSubgroup.card_dvd_of_le hle

end Groups

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : Table X Y} {l : Side X} {r : Side Y}

/-- Candidate order of the intersection of two probes. Division is
exact whenever the data are realizable and the probes are observed. -/
def Table.commonCount (t : Table X Y) (A : AddSubgroup X) (B : AddSubgroup Y) : ℕ :=
  (t.n A ⊥ * t.n ⊥ B) / t.n A B

def Table.commonOrder (t : Table X Y) : ℕ := t.commonCount ⊤ ⊤

/-- An arithmetic test on the observations, without selecting generators. -/
def Table.CyclicCounts (t : Table X Y) : Prop :=
  ∀ A B, t.lhs.use A → t.rhs.use B →
    t.n A B * Nat.gcd (t.commonCount A ⊤) (t.commonCount ⊤ B) =
      t.n A ⊥ * t.n ⊥ B

theorem Fits.index_pos {M : AddSubgroup (X × Y)} (ok : Fits t M)
    (A : AddSubgroup X) (B : AddSubgroup Y) (ha : t.lhs.use A) (hb : t.rhs.use B) :
    0 < t.n A B := by
  have := ok.finite
  rw [← ok.reads A B ha hb, FromLattice.read]
  exact Nat.card_pos

theorem LeftValid.trace_order (okl : LeftValid t l) (ex : ∃ M, Fits t M)
    (A : AddSubgroup X) (ha : t.lhs.use A) : Nat.card (l.trace A) = t.commonCount A ⊤ := by
  obtain ⟨_, ok⟩ := ex
  rw [Table.commonCount, ← (okl A ha).2, Nat.mul_div_cancel_left _ (ok.index_pos _ _ ha t.rhs.full)]

theorem RightValid.trace_order (okr : RightValid t r) (ex : ∃ M, Fits t M)
    (B : AddSubgroup Y) (hb : t.rhs.use B) : Nat.card (r.trace B) = t.commonCount ⊤ B := by
  obtain ⟨_, ok⟩ := ex
  rw [Table.commonCount, ← (okr B hb).2, Nat.mul_div_cancel_left _ (ok.index_pos _ _ t.lhs.full hb)]

theorem LeftValid.mark_order (okl : LeftValid t l) (ex : ∃ M, Fits t M) :
    Nat.card l.mark = t.commonOrder := by
  simpa only [Side.trace_top, AddSubgroup.card_top, Table.commonOrder] using
    okl.trace_order ex ⊤ t.lhs.full

theorem RightValid.mark_order (okr : RightValid t r) (ex : ∃ M, Fits t M) :
    Nat.card r.mark = t.commonOrder := by
  simpa only [Side.trace_top, AddSubgroup.card_top, Table.commonOrder] using
    okr.trace_order ex ⊤ t.rhs.full

/-- The observed common order is the order of the actual common subgroup. -/
theorem Fits.common_order {M : AddSubgroup (X × Y)} (ok : Fits t M) :
    Nat.card (FromLattice.common M) = t.commonOrder := by
  have := ok.finite
  exact (FromLattice.valid_left M ok).mark_order ⟨M, ok⟩

/-- A cyclic intersection in even one realization forces the gcd identity.
Thus any failed identity rules out *every* cyclic realization. -/
theorem Fits.cyclic_counts {M : AddSubgroup (X × Y)} (ok : Fits t M)
    (hc : IsAddCyclic (FromLattice.common M)) : t.CyclicCounts := by
  have := ok.finite
  intro A B ha hb
  have ex : ∃ N, Fits t N := ⟨M, ok⟩
  have h := FromLattice.overlap_count M ok A B ha hb
  erw [cyclic_intersection (H := FromLattice.common M) ((FromLattice.leftSide M).trace A)
      ((FromLattice.rightSide M).trace B), (FromLattice.valid_left M ok).trace_order ex A ha,
    (FromLattice.valid_right M ok).trace_order ex B hb] at h
  exact h

/-- For locally valid cyclic marks every identification gives the same
counts. Both trace orders and their required overlap are observable. -/
theorem cyclic_identification (okl : LeftValid t l) (okr : RightValid t r)
    (ex : ∃ M, Fits t M) (cl : IsAddCyclic l.mark)
    (e : l.mark ≃+ r.mark) :
    (∀ A B, t.lhs.use A → t.rhs.use B →
      t.n A B * Nat.card ↥(l.trace A ⊓ (r.trace B).comap e.toAddMonoidHom) =
        t.n A ⊥ * t.n ⊥ B) ↔ t.CyclicCounts := by
  unfold Table.CyclicCounts
  have h (A B) (ha : t.lhs.use A) (hb : t.rhs.use B) :
      Nat.card ↥(l.trace A ⊓ (r.trace B).comap e.toAddMonoidHom) =
        Nat.gcd (t.commonCount A ⊤) (t.commonCount ⊤ B) := by
    erw [cyclic_intersection, AddSubgroup.comap_equiv_eq_map_symm e (r.trace B),
      AddSubgroup.card_map_of_injective e.symm.injective,
      okl.trace_order ex A ha, okr.trace_order ex B hb]
  constructor
  · intro test A B ha hb
    rw [← h A B ha hb]
    exact test A B ha hb
  · intro test A B ha hb
    rw [h A B ha hb]
    exact test A B ha hb

theorem cyclic_matches_iff (okl : LeftValid t l) (okr : RightValid t r)
    (cl : IsAddCyclic l.mark) (cr : IsAddCyclic r.mark) (ex : ∃ M, Fits t M) :
    Matches t l r ↔ t.CyclicCounts := by
  constructor
  · rintro ⟨e, he⟩
    exact (cyclic_identification okl okr ex cl e).mp he
  · intro h
    let e := addEquivOfAddCyclicCardEq ((okl.mark_order ex).trans (okr.mark_order ex).symm)
    exact ⟨e, (cyclic_identification okl okr ex cl e).mpr h⟩

/-- Corollary 2, using only one cyclic realization of the table. -/
theorem cyclic_matches (okl : LeftValid t l) (okr : RightValid t r)
    (cl : IsAddCyclic l.mark) (cr : IsAddCyclic r.mark)
    (ex : ∃ M, Fits t M ∧ IsAddCyclic (FromLattice.common M)) : Matches t l r := by
  obtain ⟨M, ok, hc⟩ := ex
  exact (cyclic_matches_iff okl okr cl cr ⟨M, ok⟩).mpr (ok.cyclic_counts hc)

/-- Squarefree common order suffices. Neither local side needs to have
previously appeared in a global realization. -/
theorem squarefree_matches (okl : LeftValid t l) (okr : RightValid t r)
    (ex : ∃ M, Fits t M) (sq : Squarefree t.commonOrder) : Matches t l r := by
  have cl : IsAddCyclic l.mark :=
    cyclic_of_squarefree ((okl.mark_order ex).symm ▸ sq)
  have cr : IsAddCyclic r.mark :=
    cyclic_of_squarefree ((okr.mark_order ex).symm ▸ sq)
  obtain ⟨M, ok⟩ := ex
  have := ok.finite
  exact cyclic_matches okl okr cl cr ⟨M, ok, cyclic_of_squarefree (ok.common_order.symm ▸ sq)⟩

end ForcedLatticeStages
