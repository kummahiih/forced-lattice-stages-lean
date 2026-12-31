import ForcedLatticeStages.CauchyBinet

/-!
# The explicit table of §8

Use the same block sizes on both sides, with the second and third *labels*
exchanged on the right. This keeps the order of the four weights constant.
-/

namespace ForcedLatticeStages.Example
open Averaging Harmonic FourLines

variable {q p : ℕ} [Fact p.Prime]

def label : Blocks q → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

def switch : Fin 4 → Fin 4 :=
  Fin.cases 0 (Fin.cases 2 (Fin.cases 1 (fun _ => 3)))

def other (i : Blocks q) := switch (label i)

theorem swap_point {K : Type} [Field K] (x : Quad K) (i : Blocks q) :
    point x (other i) = point x.swap (label i) := by
  rcases i with _|(_|(_|_)) <;> rfl

theorem onto (hq : 0 < q) : Function.Surjective (label : Blocks q → Fin 4) := by
  intro i
  fin_cases i
  · exact ⟨.inl ⟨0,hq⟩, rfl⟩
  · exact ⟨.inr (.inl ⟨0, by omega⟩), rfl⟩
  · exact ⟨.inr (.inr (.inl ⟨0, by omega⟩)), rfl⟩
  · exact ⟨.inr (.inr (.inr ⟨0, by omega⟩)), rfl⟩

theorem other_onto (hq : 0 < q) : Function.Surjective (other : Blocks q → Fin 4) := by
  intro i
  obtain ⟨j,h⟩ := onto hq (switch i)
  refine ⟨j, ?_⟩
  rw [other, h]
  fin_cases i <;> rfl

theorem size (q : ℕ) : Fintype.card (Blocks q) = 9*q := by
  simp only [Blocks, Fintype.card_sum, Fintype.card_fin]
  omega

noncomputable def target (p q : ℕ) [Fact p.Prime] :
    Table (Blocks q → ℤ) (Blocks q → ℤ) :=
  table label other (fun _ => 1) (fun _ => 1) (diagonal (ZMod p))

theorem realizes (h2 : (2 : ZMod p) ≠ 0) {x : Quad (ZMod p)} (hx : Distinct x)
    {u v : Blocks q → ZMod p} (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    Fits (target p q) (lattice label other u v x) :=
  fits (fun _ => one_ne_zero) (fun _ => one_ne_zero) (distinct_diagonal h2) hu hv hx

theorem all_common (hq : 0 < q) (h2 : (2 : ZMod p) ≠ 0)
    {M} (ok : Fits (target p q) M) :
    Nat.card (FromLattice.common M) = p^2 ∧ ¬ IsAddCyclic (FromLattice.common M) :=
  ⟨common_card (fun _ => one_ne_zero) (fun _ => one_ne_zero)
     (distinct_diagonal h2) (onto hq) (other_onto hq) ok,
   noncyclic (fun _ => one_ne_zero) (fun _ => one_ne_zero)
     (distinct_diagonal h2) (onto hq) (other_onto hq) ok⟩

local instance : Fact (Nat.Prime 83) := ⟨by decide⟩

/-- Two concrete members of a nonempty fiber of dimension 252. -/
theorem profile_83 :
    Fintype.card (Blocks 14) + Fintype.card (Blocks 14) = 252 ∧
    Fits (target 83 14) (lattice label other (fun _ => 1) (fun _ => 1) (diagonal (ZMod 83))) ∧
    Fits (target 83 14) (lattice label other (fun _ => 1) (fun _ => 1) (diagonal (ZMod 83)).swap) ∧
    ∀ M, Fits (target 83 14) M →
      Nat.card (FromLattice.common M) = 83^2 ∧ ¬ IsAddCyclic (FromLattice.common M) := by
  have two : (2 : ZMod 83) ≠ 0 := by decide
  exact ⟨by rw [size], realizes two (distinct_diagonal two) (fun _ => one_ne_zero)
    (fun _ => one_ne_zero), realizes two (distinct_diagonal two).swap
      (fun _ => one_ne_zero) (fun _ => one_ne_zero), fun _ ok => all_common (by decide) two ok⟩

end ForcedLatticeStages.Example
