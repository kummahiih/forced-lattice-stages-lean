import ForcedLatticeStages.Thresholds
import ForcedLatticeStages.CodeLink
import ForcedLatticeStages.FourLinesConverse

/-!
# Sharp determinant tests over the actual fiber

Both sides of the comparison are tested on *all* positive-rank independent
families of integer rows. The left rows pair to multiples of p with the
section. The right rows belong to the projected subgroup. This statement
does not mention any model for the unknown lattice.
-/

namespace ForcedLatticeStages
open MinorBounds

namespace Metric
variable {E : Type} [Fintype E]

def annihilates (p : ℕ) (K : AddSubgroup (E → ℤ)) (z : E → ℤ) : Prop :=
  ∀ a ∈ K, reduce E p z ⬝ᵥ reduce E p a = 0

def Rows (P : (E → ℤ) → Prop) {r : ℕ} (A : Matrix (Fin r) E ℤ) : Prop :=
  0 < r ∧ (over ℚ A).rank = r ∧ ∀ i, P (A.row i)

def Test [LinearOrder E] (p : ℕ) (K P : AddSubgroup (E → ℤ)) : Prop :=
  ∀ {r s : ℕ} {A : Matrix (Fin r) E ℤ} {B : Matrix (Fin s) E ℤ},
    Rows (annihilates p K) A → Rows (· ∈ P) B → Example.Clears p A B

end Metric

namespace Example
open Averaging Harmonic FourLines Metric

variable {q p r : ℕ} [Fact p.Prime] {x : Quad (ZMod p)} {u v : Blocks q → ZMod p}
    {A : Matrix (Fin r) (Blocks q) ℤ}

private theorem code_rows {C : Submodule (ZMod p) (Blocks q → ZMod p)} :
    words (over (ZMod p) A) ≤ C ↔ ∀ i, reduce _ p (A.row i) ∈ C := by
  rw [words, Submodule.span_le]
  exact ⟨fun h i => h (Set.mem_range_self i), fun h _ ⟨i,hi⟩ => hi ▸ h i⟩

theorem left_rows (hq : 0 < q) (hx : Distinct x) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    Rows (annihilates p (sectionAt (lattice label other u v x))) A ↔
      Trial (Equiv.refl _) x u A := by
  constructor
  · rintro ⟨pos,full,rows⟩
    exact ⟨pos,hu,full,code_rows.mpr fun i => (orthogonal_iff hq hx hu hv _).mp (rows i)⟩
  · intro ha
    exact ⟨ha.pos,ha.full,fun i => (orthogonal_iff hq hx hu hv _).mpr (code_rows.mp ha.code i)⟩

theorem right_rows (hq : 0 < q) (hx : Distinct x) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    Rows (· ∈ projected (lattice label other u v x)) A ↔
      Trial (Equiv.refl _) x.swap v A := by
  constructor
  · rintro ⟨pos,full,rows⟩
    exact ⟨pos,hv,full,code_rows.mpr fun i => (projected_iff hq hx hu v _).mp (rows i)⟩
  · intro ha
    exact ⟨ha.pos,ha.full,fun i => (projected_iff hq hx hu v _).mpr (code_rows.mp ha.code i)⟩

theorem classified (hq : 0 < q) (h2 : (2 : ZMod p) ≠ 0) {M} (ok : Fits (target p q) M) :
    ∃ (u v : Blocks q → ZMod p) (x : Quad (ZMod p)),
      (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ Distinct x ∧ M = lattice label other u v x :=
  realization (fun _ => one_ne_zero) (fun _ => one_ne_zero) (distinct_diagonal h2)
    (onto hq) (other_onto hq) ok

variable [LinearOrder (Blocks q)]

theorem joint_fiber (hq : 0 < q) (h2 : (2 : ZMod p) ≠ 0) :
    (∀ M, Fits (target p q) M → Test p (sectionAt M) (projected M)) ↔
      Joint p (Equiv.refl (Blocks q)) := by
  constructor
  · intro all x hx r s u v A B ha hb
    exact all _ (realizes h2 hx ha.units hb.units)
      ((left_rows hq hx ha.units hb.units).mpr ha)
      ((right_rows hq hx ha.units hb.units).mpr hb)
  · intro test M ok
    obtain ⟨u,v,x,hu,hv,hx,rfl⟩ := classified hq h2 ok
    intro r s A B ha hb
    exact test x hx ((left_rows hq hx hu hv).mp ha) ((right_rows hq hx hu hv).mp hb)

theorem separate_fiber (hq : 0 < q) (h2 : (2 : ZMod p) ≠ 0) :
    (∀ M N, Fits (target p q) M → Fits (target p q) N →
      Test p (sectionAt M) (projected N)) ↔ Separate p (Equiv.refl (Blocks q)) := by
  constructor
  · intro all x y hx hy r s u v A B ha hb
    exact all _ _ (realizes h2 hx ha.units hb.units) (realizes h2 hy ha.units hb.units)
      ((left_rows hq hx ha.units hb.units).mpr ha)
      ((right_rows hq hy ha.units hb.units).mpr hb)
  · intro test M N hm hn
    obtain ⟨u,v,x,hu,hv,hx,rfl⟩ := classified hq h2 hm
    obtain ⟨u',v',y,hu',hv',hy,rfl⟩ := classified hq h2 hn
    intro r s A B ha hb
    exact test x y hx hy ((left_rows hq hx hu hv).mp ha) ((right_rows hq hy hu' hv').mp hb)

/-- The two strict thresholds. The only parameter restrictions are p prime,
p at least five and q positive. -/
theorem fiber_thresholds (hq : 0 < q) (hp : 5 ≤ p) :
    ((∀ M, Fits (target p q) M → Test p (sectionAt M) (projected M)) ↔
      p^4 < 1260*q^4) ∧
    ((∀ M N, Fits (target p q) M → Fits (target p q) N →
      Test p (sectionAt M) (projected N)) ↔ p^4 < 1225*q^4) := by
  have two : (2 : ZMod p) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide : 0 < 2) (by omega))
    simpa using this
  have three : (3 : ZMod p) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide : 0 < 3) (by omega))
    simpa using this
  exact ⟨(joint_fiber hq two).trans (joint_iff _ hq hp two three),
    (separate_fiber hq two).trans (separate_iff _ hq hp two)⟩

end Example
end ForcedLatticeStages
