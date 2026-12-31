import ForcedLatticeStages.Observations

/-!
# Exact compatibility and universal forcing

We prove equality of attainable pairs of subgroups, before taking any
slopes. This permits any side-local test in place of a metric inequality.
In particular, no coordinates or inner products are changed by gluing.
-/

namespace ForcedLatticeStages
open Gluing

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {t : Table X Y}
  {l : Side X} {r : Side Y}

/-- Every matching realizes all observed relative indices at once. -/
theorem realize_match (hl : LeftValid t l) (hr : RightValid t r)
    (matchData : Matches t l r) :
    ∃ M, Fits t M ∧ sectionAt M = l.val.ker ∧ projected M = r.projectedKernel := by
  obtain ⟨e, align⟩ := matchData
  let f := l.mark.subtype
  let g := r.mark.subtype.comp e.toAddMonoidHom
  have hf : Function.Injective f := l.mark.subtype_injective
  have hg : Function.Injective g := r.mark.subtype_injective.comp e.injective
  have hfr : f.range ≤ l.val.range := by
    unfold f
    rw [AddSubgroup.range_subtype]
    exact l.accessible
  have hgr : g.range = r.mark := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro hz
      obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  refine ⟨lattice f g l.val r.val, ⟨?_, ?_⟩, section_eq f g l.val r.val hg, ?_⟩
  · rw [← AddSubgroup.finiteIndex_iff_finite_quotient, AddSubgroup.finiteIndex_iff,
      lattice, AddSubgroup.index_ker]
    exact Nat.card_pos.ne'
  · intro A B ha hb
    let W := overlap f g (A.map l.val) (B.map r.val)
    apply Nat.mul_right_cancel (Nat.card_pos (α := W))
    rw [lattice, AddSubgroup.relIndex_ker, image_prod, ← AddSubgroup.map_map,
      ← AddSubgroup.map_map]
    have h := mixed_card f g hf hg (A.map l.val) (B.map r.val)
    change _ = l.order A * r.order B at h
    rw [(hl A ha).1, (hr B hb).1] at h
    exact h.trans (align A B ha hb).symm
  · unfold projected Side.projectedKernel
    rw [projection_eq f g l.val r.val hfr, hgr]

/-- The extension problem for a prescribed section and projected lattice.
Both implications are constructive at the level of existence. -/
theorem compatible_iff (t : Table X Y) (K : AddSubgroup X) (P : AddSubgroup Y) :
    (∃ M, Fits t M ∧ sectionAt M = K ∧ projected M = P) ↔
      ∃ (l : Side X) (r : Side Y), LeftValid t l ∧ RightValid t r ∧ Matches t l r ∧
        l.val.ker = K ∧ r.projectedKernel = P := by
  constructor
  · rintro ⟨M, ok, rfl, rfl⟩
    have := ok.finite
    exact ⟨FromLattice.leftSide M, FromLattice.rightSide M, FromLattice.valid_left M ok,
      FromLattice.valid_right M ok, FromLattice.matches_self M ok,
      FromLattice.section_ker M, FromLattice.proj_ker M⟩
  · rintro ⟨l, r, hl, hr, h, rfl, rfl⟩
    exact realize_match hl hr h

/-- Theorem 1 for any predicate on the two side lattices. -/
theorem universal_iff (t : Table X Y) (test : AddSubgroup X → AddSubgroup Y → Prop) :
    (∀ M, Fits t M → test (sectionAt M) (projected M)) ↔
      ∀ l r, LeftValid t l → RightValid t r → Matches t l r →
        test l.val.ker r.projectedKernel := by
  constructor
  · intro all l r hl hr h
    obtain ⟨M, ok, hK, hP⟩ := realize_match hl hr h
    rw [← hK, ← hP]
    exact all M ok
  · intro all M h
    obtain ⟨l, r, hl, hr, edge, hK, hP⟩ :=
      (compatible_iff t _ _).mp ⟨M, h, rfl, rfl⟩
    rw [← hK, ← hP]
    exact all l r hl hr edge

/-- The numerical cut criterion for arbitrary ordered side functionals. -/
theorem forcing_iff {D : Type*} [LT D] (t : Table X Y)
    (a : AddSubgroup X → D) (b : AddSubgroup Y → D) :
    (∀ M, Fits t M → a (sectionAt M) < b (projected M)) ↔
      ∀ l r, LeftValid t l → RightValid t r → Matches t l r →
        a l.val.ker < b r.projectedKernel :=
  universal_iff t (fun K P => a K < b P)

/-- Changing the ambient realization of a record transports every edge.
Trace equality is equality of labeled subgroups after transport, not just
a list of equal cardinalities. -/
def SameRecord (p : Probes X) (l l' : Side X) : Prop :=
  ∃ e : l.mark ≃+ l'.mark, ∀ A, p.use A → l.trace A = (l'.trace A).comap e.toAddMonoidHom

theorem transport_match {l' : Side X} {r' : Side Y} (edge : Matches t l r)
    (hl : SameRecord t.lhs l l') (hr : SameRecord t.rhs r r') : Matches t l' r' := by
  obtain ⟨e, he⟩ := edge
  obtain ⟨u, hu⟩ := hl
  obtain ⟨v, hv⟩ := hr
  let w := (u.symm.trans e).trans v
  refine ⟨w, fun A B ha hb => ?_⟩
  have key : (l.trace A ⊓ (r.trace B).comap e.toAddMonoidHom).map u.toAddMonoidHom =
      l'.trace A ⊓ (r'.trace B).comap w.toAddMonoidHom := by
    rw [hu A ha, hv B hb]
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
      refine ⟨hx, ?_⟩
      change v (e (u.symm (u x))) ∈ r'.trace B
      rw [u.symm_apply_apply]
      exact hy
    · rintro ⟨hx, hy⟩
      refine ⟨u.symm z, ⟨?_, hy⟩, u.apply_symm_apply z⟩
      change u (u.symm z) ∈ l'.trace A
      rwa [u.apply_symm_apply]
  rw [← key, AddSubgroup.card_map_of_injective u.injective]
  exact he A B ha hb

end ForcedLatticeStages
