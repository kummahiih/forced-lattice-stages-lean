import ForcedLatticeStages.MinorBounds

/-!
# Rescaling generators and preserving modular row containment

These arguments apply to arbitrary moduli. In particular, proportionality
by a unit is stronger than proportionality by a nonzero scalar when the
coefficient ring has zero divisors.
-/

namespace ForcedLatticeStages.Rescale

open MinorBounds

variable {E N : Type*} {m : ℕ}

/-- The actual row span of the integral matrix after reduction. -/
noncomputable def residues (m : ℕ) (X : Matrix N E ℤ) : Submodule (ZMod m) (E → ZMod m) :=
  Submodule.span (ZMod m) (Set.range (over (ZMod m) X).row)

/-- Multiplication by a unit independently in each coordinate. -/
def diagonal (u : E → (ZMod m)ˣ) : (E → ZMod m) ≃ₗ[ZMod m] (E → ZMod m) where
  toFun w i := u i * w i
  invFun w i := ↑(u i)⁻¹ * w i
  left_inv w := funext fun _ => Units.inv_mul_cancel_left _ _
  right_inv w := funext fun _ => Units.mul_inv_cancel_left _ _
  map_add' a b := by ext; simp [mul_add]
  map_smul' c w := by ext; simp [mul_left_comm]

theorem card_rescaled (D : Submodule (ZMod m) (E → ZMod m)) (u : E → (ZMod m)ˣ) :
    Nat.card (D.map (diagonal u).toLinearMap) = Nat.card D :=
  (Nat.card_congr (Submodule.equivMapOfInjective (diagonal u).toLinearMap
    (diagonal u).injective D).toEquiv).symm

section Columns

variable {X Y : Matrix N E ℤ} {D : Submodule (ZMod m) (E → ZMod m)}

/-- A linear modification of the columns may act differently off D. -/
theorem transfer (h : D ≤ residues m X)
    (f g : (E → ZMod m) →ₗ[ZMod m] (E → ZMod m))
    (rows : ∀ k, f ((over (ZMod m) X).row k) = (over (ZMod m) Y).row k)
    (agree : ∀ w ∈ D, f w = g w) : D.map g ≤ residues m Y := by
  have he : (residues m X).map f = residues m Y := by
    unfold residues
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span (ZMod m)) (congrArg Set.range (funext rows))
  rintro _ ⟨w,hw,rfl⟩
  rw [← he, ← agree w hw]
  exact ⟨w,h hw,rfl⟩

variable [DecidableEq E]

/-- Replace coordinate i by a linear functional. -/
def replaceAt (i : E) (f : (E → ZMod m) →ₗ[ZMod m] ZMod m) :
    (E → ZMod m) →ₗ[ZMod m] (E → ZMod m) where
  toFun w j := if j = i then f w else w j
  map_add' a b := by ext j; by_cases h : j = i <;> simp [h]
  map_smul' c w := by ext j; by_cases h : j = i <;> simp [h]

private theorem replace_rows (i : E) (z : N → ℤ)
    (f : (E → ZMod m) →ₗ[ZMod m] ZMod m)
    (hz : ∀ k, f ((over (ZMod m) X).row k) = (z k : ZMod m)) (k : N) :
    replaceAt i f ((over (ZMod m) X).row k) =
      (over (ZMod m) (X.updateCol i z)).row k := by
  funext j
  change (if j = i then f ((over (ZMod m) X).row k) else (X k j : ZMod m)) =
    ((X.updateCol i z k j : ℤ) : ZMod m)
  rw [Matrix.updateCol_apply, hz, apply_ite Int.cast]

/-- Theorem 5, copying a column. If i is a unit multiple of j on D,
copying j to i rescales D by the inverse unit at i alone. -/
theorem copy_column (h : D ≤ residues m X) (i j : E) (u : (ZMod m)ˣ)
    (hu : ∀ w ∈ D, w i = u * w j) :
    D.map (diagonal (fun k => if k = i then u⁻¹ else 1)).toLinearMap ≤
      residues m (X.updateCol i (X.col j)) := by
  let f : (E → ZMod m) →ₗ[ZMod m] ZMod m := LinearMap.proj j
  refine transfer h (replaceAt i f) _ (replace_rows i (X.col j) f (fun _ => rfl)) ?_
  intro w hw
  funext k
  change (if k = i then w j else w k) =
    (↑(if k = i then u⁻¹ else 1) : ZMod m) * w k
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl, ite_eq_left rfl, hu w hw, Units.inv_mul_cancel_left]
  · rw [ite_eq_right hk, ite_eq_right hk, Units.val_one, one_mul]

/-- Theorem 5, replacing a coordinate vanishing on D with a zero column. -/
theorem zero_column (h : D ≤ residues m X) (i : E) (hz : ∀ w ∈ D, w i = 0) :
    D ≤ residues m (X.updateCol i 0) := by
  have he := replace_rows (m := m) (X := X) i 0 0 (by simp)
  have hc : ∀ w ∈ D, replaceAt i (0 : (E → ZMod m) →ₗ[ZMod m] ZMod m) w =
      (LinearMap.id : (E → ZMod m) →ₗ[ZMod m] (E → ZMod m)) w := by
    intro w hw
    funext j
    change (if j = i then 0 else w j) = w j
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl,hz w hw]
    · exact ite_eq_right hj
  simpa only [Submodule.map_id] using transfer h _ _ he hc

end Columns



section Generators

variable {S T G : Type} [Fintype S] [Fintype T] [AddCommGroup G] [Module (ZMod m) G]

/-- Evaluate an integral linear combination of the labeled generators. -/
def evaluate (m : ℕ) {G : Type} [AddCommGroup G] [Module (ZMod m) G] (g : S → G) :
    (S → ℤ) →+ G where
  toFun z := ∑ i, (z i : ZMod m) • g i
  map_zero' := by simp
  map_add' z w := by simp [add_smul, Finset.sum_add_distrib]

private theorem coordinate_le (A : Set S) (g : S → G) (u : S → ZMod m) :
    (axes A).map (evaluate m (fun i => u i • g i)) ≤ (axes A).map (evaluate m g) := by
  choose v hv using fun i => ZMod.intCast_surjective (u i)
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨fun i => z i * v i, fun i hi => by simp [hz i hi], ?_⟩
  change (∑ i, ((z i * v i : ℤ) : ZMod m) • g i) =
    ∑ i, (z i : ZMod m) • u i • g i
  simp only [Int.cast_mul,hv,mul_smul]

/-- The subgroups generated by all labeled subsets are unchanged, even
before passing to their cardinalities. -/
theorem coordinate_image (A : Set S) (g : S → G) (u : S → (ZMod m)ˣ) :
    (axes A).map (evaluate m (fun i => (u i : ZMod m) • g i)) =
      (axes A).map (evaluate m g) := by
  refine le_antisymm (coordinate_le A g (fun i => (u i : ZMod m))) ?_
  simpa only [smul_smul, Units.inv_mul, one_smul] using
    coordinate_le A (fun i => (u i : ZMod m) • g i) (fun i => (↑(u i)⁻¹ : ZMod m))

theorem reading (A : Set S) (g : S → G) (u : S → (ZMod m)ˣ) :
    (evaluate m (fun i => (u i : ZMod m) • g i)).ker.relIndex (axes A) =
      (evaluate m g).ker.relIndex (axes A) := by
  rw [AddSubgroup.relIndex_ker, AddSubgroup.relIndex_ker, coordinate_image]

/-- Independent unit choices on both sides preserve every mixed reading
of the actual integer kernels. -/
theorem mixed_reading (A : Set S) (B : Set T) (g : S → G) (j : T → G)
    (u : S → (ZMod m)ˣ) (v : T → (ZMod m)ˣ) :
    ((evaluate m (fun i => (u i : ZMod m) • g i)).coprod
      (evaluate m (fun k => (v k : ZMod m) • j k))).ker.relIndex ((axes A).prod (axes B)) =
    ((evaluate m g).coprod (evaluate m j)).ker.relIndex ((axes A).prod (axes B)) := by
  rw [AddSubgroup.relIndex_ker, AddSubgroup.relIndex_ker, image_prod, image_prod,
    coordinate_image, coordinate_image]

end Generators


end ForcedLatticeStages.Rescale
