import ForcedLatticeStages.Profile

/-!
# The two codes of the four-line lattice

The projected lattice is the inverse image of the right evaluation code.
A residue vector lies in the left evaluation code exactly when its dot
product with every integral vector in the section vanishes modulo p.
-/

namespace ForcedLatticeStages.FourLines

open Harmonic MinorBounds

variable {S T : Type} [Fintype S] {p : ℕ} [Fact p.Prime] {s : S → Fin 4} {t : T → Fin 4}
  {x : Quad (ZMod p)} {u : S → ZMod p} {v : T → ZMod p}

private theorem surj_columns (hu : ∀ i, u i ≠ 0) (h : Distinct x)
    (hs : Function.Surjective s) : Function.Surjective (columns s u x) := by
  obtain ⟨i,hi⟩ := hs 0
  obtain ⟨j,hj⟩ := hs 1
  have eq := plane_eq (s := s) (A := Set.univ) hu h
    ⟨i,Set.mem_univ _,j,Set.mem_univ _,by rw [hi,hj]; decide⟩
  rw [axes_full, ← AddMonoidHom.range_eq_map] at eq
  exact AddMonoidHom.range_eq_top.mp eq

/-- All four tests together detect every nonzero vector in the plane. -/
theorem section_eq (hv : ∀ j, v j ≠ 0) (h : Distinct x) (ht : Function.Surjective t)
    (u : S → ZMod p) : sectionAt (lattice s t u v x) = (columns s u x).ker := by
  obtain ⟨i,hi⟩ := ht 0
  obtain ⟨j,hj⟩ := ht 1
  have inj := outside_injective (t := t) (B := ∅) hv h
    ⟨i,Set.notMem_empty _,j,Set.notMem_empty _,by rw [hi,hj]; decide⟩
  ext a
  change tests t v x (columns s u x a) + reduce T p 0 = 0 ↔ columns s u x a = 0
  rw [map_zero,add_zero]
  constructor
  · intro ha
    apply inj
    rw [outside,AddMonoidHom.comp_apply,ha,map_zero,map_zero]
  · intro ha
    rw [ha,map_zero]

/-- Every plane vector can be supplied by an integral left half. -/
theorem projected_eq (hu : ∀ i, u i ≠ 0) (h : Distinct x) (hs : Function.Surjective s)
    (v : T → ZMod p) : projected (lattice s t u v x) =
      (tests t v x).range.comap (reduce T p) := by
  ext b
  constructor
  · rintro ⟨⟨a,b⟩,hab,rfl⟩
    change tests t v x (columns s u x a) + reduce T p b = 0 at hab
    refine ⟨-columns s u x a, ?_⟩
    rw [map_neg, eq_neg_of_add_eq_zero_left hab, neg_neg]
    rfl
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha⟩ := surj_columns hu h hs (-z)
    refine ⟨(a,b), ?_, rfl⟩
    change tests t v x (columns s u x a) + reduce T p b = 0
    rw [ha,map_neg,hz,neg_add_cancel]

/-- The determinant tests are all linear evaluations, with a quarter-turn
on the two coefficients. -/
theorem tests_iff (t : T → Fin 4) (v : T → ZMod p) (x : Quad (ZMod p)) (b : T → ZMod p) :
    b ∈ (tests t v x).range ↔ b ∈ (evaluate x t v).range := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨(-z.2,z.1), ?_⟩
    funext j
    simp only [evaluate,tests,det,LinearMap.coe_mk,AddHom.coe_mk,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    ring
  · rintro ⟨z,rfl⟩
    refine ⟨(z.2,-z.1), ?_⟩
    funext j
    simp only [evaluate,tests,det,LinearMap.coe_mk,AddHom.coe_mk,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    ring

private theorem scale (f : ZMod p × ZMod p →+ ZMod p)
    (c : ZMod p) (z : ZMod p × ZMod p) : f (c • z) = c * f z := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective c
  rw [Int.cast_smul_eq_zsmul, map_zsmul, zsmul_eq_mul]

private theorem linear_eval (f : ZMod p × ZMod p →+ ZMod p) (z : ZMod p × ZMod p) :
    f z = z.1 * f (1,0) + z.2 * f (0,1) := by
  rw [← scale, ← scale, ← map_add]
  simp [Prod.smul_mk]

private theorem dot_columns (f : ZMod p × ZMod p →+ ZMod p) (s : S → Fin 4)
    (u : S → ZMod p) (x : Quad (ZMod p)) (a : S → ℤ) :
    evaluate x s u (f (1,0), f (0,1)) ⬝ᵥ reduce S p a = f (columns s u x a) := by
  change _ = f (∑ i, ((a i : ZMod p) * u i) • point x (s i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scale,linear_eval f (point x (s i))]
  simp only [evaluate,reduce,LinearMap.coe_mk,AddHom.coe_mk,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  ring

private theorem equal_of_dot (z w : S → ZMod p)
    (h : ∀ a : S → ℤ, z ⬝ᵥ reduce S p a = w ⬝ᵥ reduce S p a) : z = w := by
  classical
  funext i
  have hh := h (Pi.single i 1)
  have he : reduce S p (Pi.single i 1) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [reduce]
    · simp [reduce, Pi.single_eq_of_ne hj]
  rwa [he,dotProduct_single_one,dotProduct_single_one] at hh

/-- A residue functional annihilates the section precisely if it factors
through the plane. No auxiliary choice of lifts is required. -/
theorem annihilates_iff (hx : Distinct x) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hs : Function.Surjective s) (ht : Function.Surjective t) (z : S → ZMod p) :
    (∀ a ∈ sectionAt (lattice s t u v x), z ⬝ᵥ reduce S p a = 0) ↔
      z ∈ (evaluate x s u).range := by
  rw [section_eq hv hx ht u]
  constructor
  · intro hz
    let d : (S → ℤ) →+ ZMod p :=
      { toFun := fun a => z ⬝ᵥ reduce S p a
        map_zero' := by simp
        map_add' := by intro a b; rw [map_add, dotProduct_add] }
    have hk : (columns s u x).ker ≤ d.ker := fun a ha => hz a ha
    let f := (columns s u x).liftOfSurjective (surj_columns hu hx hs) ⟨d,hk⟩
    refine ⟨(f (1,0), f (0,1)), equal_of_dot _ _ ?_⟩
    intro a
    rw [dot_columns]
    exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ a
  · rintro ⟨z,rfl⟩ a ha
    let f : ZMod p × ZMod p →+ ZMod p :=
      { toFun := fun y => z.1 * y.1 + z.2 * y.2
        map_zero' := by simp
        map_add' := by intro a b; simp; ring }
    have he : (f (1,0), f (0,1)) = z := by simp [f]
    have eq := dot_columns f s u x a
    rw [he, show columns s u x a = 0 from ha, map_zero] at eq
    exact eq

end ForcedLatticeStages.FourLines

namespace ForcedLatticeStages.Example

open Harmonic Averaging MinorBounds FourLines

variable {q p : ℕ} [Fact p.Prime] {x : Quad (ZMod p)} {u v : Blocks q → ZMod p}

/-- Membership in the projected lattice with the right-side weights. -/
theorem projected_iff (hq : 0 < q) (hx : Distinct x) (hu : ∀ i, u i ≠ 0)
    (v : Blocks q → ZMod p) (b : Blocks q → ℤ) :
    b ∈ projected (lattice label other u v x) ↔
      reduce _ p b ∈ (evaluate x.swap label v).range := by
  rw [projected_eq hu hx (onto hq), AddSubgroup.mem_comap, tests_iff]
  have eq : evaluate x other v = evaluate x.swap label v := by
    apply LinearMap.ext
    intro z
    funext i
    simp [evaluate,swap_point]
  rw [eq]

/-- Membership in the modular annihilator of the section. -/
theorem orthogonal_iff (hq : 0 < q) (hx : Distinct x) (hu : ∀ i, u i ≠ 0)
    (hv : ∀ j, v j ≠ 0) (z : Blocks q → ZMod p) :
    (∀ a ∈ sectionAt (lattice label other u v x), z ⬝ᵥ reduce _ p a = 0) ↔
      z ∈ (evaluate x label u).range :=
  annihilates_iff hx hu hv (onto hq) (other_onto hq) z

end ForcedLatticeStages.Example
