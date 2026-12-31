import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Gluing across a coordinate cut (Theorem 1)

The common group `H` is equipped with two embeddings `f` and `g`. A choice
of identifying isomorphism is absorbed in `g`. For example one can take
`H = K`, `f = K.subtype` and `g = N.subtype.comp φ.toAddMonoidHom`.
All sets of coordinate labels use these same embeddings.

No finiteness is needed for the algebraic identities. The counting formula
uses `Nat.card`, so its interpretation as an observation is for finite groups.
-/

namespace ForcedLatticeStages.Gluing

variable {H G J : Type*} [AddCommGroup H] [AddCommGroup G] [AddCommGroup J]
    (f : H →+ G) (g : H →+ J)

/-- The graph with the sign needed for gluing by addition. -/
def relation : AddSubgroup (G × J) := (f.prod (-g)).range

/-- Identify the two copies of the common group. -/
abbrev Pushout := (G × J) ⧸ relation f g

def left : G →+ Pushout f g :=
  (QuotientAddGroup.mk' (relation f g)).comp (AddMonoidHom.inl G J)

def right : J →+ Pushout f g :=
  (QuotientAddGroup.mk' (relation f g)).comp (AddMonoidHom.inr G J)

theorem left_eq_right (x : G) (y : J) :
    left f g x = right f g y ↔ ∃ z, f z = x ∧ g z = y := by
  change (↑(x, (0 : J)) : Pushout f g) = ↑((0 : G), y) ↔ _
  rw [eq_comm, QuotientAddGroup.eq]
  simp [relation, AddMonoidHom.mem_range, Prod.ext_iff]

theorem left_injective (hg : Function.Injective g) : Function.Injective (left f g) := by
  intro x y he
  have h : left f g (x - y) = right f g 0 := by rw [map_sub, he, sub_self, map_zero]
  obtain ⟨z, hz, hz'⟩ := (left_eq_right f g _ _).mp h
  have : z = 0 := hg (hz'.trans (map_zero g).symm)
  exact sub_eq_zero.mp (hz.symm.trans (this ▸ map_zero f))

theorem right_injective (hf : Function.Injective f) : Function.Injective (right f g) := by
  intro x y he
  have h : left f g 0 = right f g (x - y) := by rw [map_sub, he, sub_self, map_zero]
  obtain ⟨z, hz, hz'⟩ := (left_eq_right f g _ _).mp h
  have : z = 0 := hf (hz.trans (map_zero f).symm)
  exact sub_eq_zero.mp (hz'.symm.trans (this ▸ map_zero g))

/-- The subgroups in the common group reached from both sides. -/
def overlap (A : AddSubgroup G) (B : AddSubgroup J) : AddSubgroup H :=
  A.comap f ⊓ B.comap g

theorem intersection_eq (A : AddSubgroup G) (B : AddSubgroup J) :
    A.map (left f g) ⊓ B.map (right f g) =
      (overlap f g A B).map ((left f g).comp f) := by
  ext q
  constructor
  · rintro ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩
    obtain ⟨z, rfl, rfl⟩ := (left_eq_right f g x y).mp (hx'.trans hy'.symm)
    exact ⟨z, ⟨hx, hy⟩, hx'⟩
  · rintro ⟨z, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨f z, hx, rfl⟩, ⟨g z, hy, ((left_eq_right f g _ _).mpr ⟨z, rfl, rfl⟩).symm⟩⟩

theorem overlap_card (hf : Function.Injective f) (hg : Function.Injective g)
    (A : AddSubgroup G) (B : AddSubgroup J) :
    Nat.card ↥(A.map (left f g) ⊓ B.map (right f g)) = Nat.card (overlap f g A B) := by
  rw [intersection_eq]
  exact AddSubgroup.card_map_of_injective ((left_injective f g hg).comp hf)

/-- Product formula used to pass between intersections and sums of subgroups. -/
theorem sum_card (A B : AddSubgroup G) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  rw [← A.relIndex_mul_card (A ⊔ B), AddSubgroup.relIndex_sup_left,
    inf_of_le_left le_sup_left, mul_comm (A.relIndex B), mul_assoc,
    AddSubgroup.relIndex_mul_card]

/-- Every mixed observation of the pushout depends only on the two side
orders and the order of the common trace, for any pair of subgroups. -/
theorem mixed_card (hf : Function.Injective f) (hg : Function.Injective g)
    (A : AddSubgroup G) (B : AddSubgroup J) :
    Nat.card ↥(A.map (left f g) ⊔ B.map (right f g)) * Nat.card (overlap f g A B) =
      Nat.card A * Nat.card B := by
  rw [← overlap_card f g hf hg, sum_card, AddSubgroup.card_map_of_injective (left_injective f g hg),
    AddSubgroup.card_map_of_injective (right_injective f g hf)]

section Kernels

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (a : X →+ G) (b : Y →+ J)

/-- The glued subgroup of the product of the original coordinate domains. -/
def lattice : AddSubgroup (X × Y) :=
  (((left f g).comp a).coprod ((right f g).comp b)).ker

theorem mem_lattice (x : X) (y : Y) :
    (x, y) ∈ lattice f g a b ↔ ∃ z, f z = a x ∧ g z = -(b y) := by
  change left f g (a x) + right f g (b y) = 0 ↔ _
  rw [← eq_neg_iff_add_eq_zero, ← map_neg, left_eq_right]

/-- Setting the right coordinates to zero gives the original left kernel. -/
theorem section_eq (hg : Function.Injective g) :
    (lattice f g a b).comap (AddMonoidHom.inl X Y) = a.ker := by
  ext x
  change left f g (a x) + right f g (b 0) = 0 ↔ a x = 0
  rw [map_zero, map_zero, add_zero, ← (left_injective f g hg).eq_iff (a := a x) (b := 0)]
  simp

/-- Dropping the left coordinates imposes membership in the right mark.
Only the values in the left mark need to be attainable. -/
theorem projection_eq (ha : f.range ≤ a.range) :
    (lattice f g a b).map (AddMonoidHom.snd X Y) = g.range.comap b := by
  ext y
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨z, _, hz⟩ := (mem_lattice f g a b x y).mp hxy
    exact ⟨-z, by change g (-z) = b y; rw [map_neg, hz, neg_neg]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx⟩ := ha (show f (-z) ∈ f.range from ⟨-z, rfl⟩)
    exact ⟨(x, y), (mem_lattice f g a b x y).mpr ⟨-z, hx.symm, by rw [map_neg, hz]⟩, rfl⟩

end Kernels

end ForcedLatticeStages.Gluing
