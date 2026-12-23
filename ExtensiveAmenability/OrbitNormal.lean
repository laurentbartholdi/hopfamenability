/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.NormalBasisInduction
public import ExtensiveAmenability.OrbitFiltration
public import ExtensiveAmenability.Bridge

/-! # Induction from the stabilizer of the unit -/

@[expose] public section

open HopfAmenability TensorProduct
namespace ExtensiveAmenability.Orbit
noncomputable section

variable {k B K Q M : Type*} [Field k] [Ring B] [HopfAlgebra k B]
variable [Ring K] [HopfAlgebra k K] [AddCommGroup Q] [Module k Q] [Coalgebra k Q]
variable [AddCommGroup M] [Module k M] [Module B (SymmetricAlgebra k M)]
  [IsScalarTower k B (SymmetricAlgebra k M)]
local notation "S" => SymmetricAlgebra k M

theorem quotient_exists (σ : Q →ₗc[k] B) (i : HopfAlgebraHom (k := k) (H := K) B)
    (θ : Q ⊗[k] K ≃ₗ[k] B) (hθ : ∀ q x, θ (q ⊗ₜ[k] x) = σ q * i x) :
    ∃ π : B →ₗc[k] Q, ∀ q x, π (σ q * i x) = Coalgebra.counit (R := k) x • q := by
  let f := (Bialgebra.mulCoalgHom k B).comp (Coalgebra.TensorProduct.map σ i.toCoalgHom)
  have he : f.toLinearMap = θ.toLinearMap := by
    ext q x
    exact (hθ q x).symm
  let e := CoalgEquiv.ofBijective (f := f)
    (show Function.Bijective f.toLinearMap by rw [he]; exact θ.bijective)
  let p := (Coalgebra.TensorProduct.rid k k Q).toCoalgHom.comp
    ((Coalgebra.counitCoalgHom k K).lTensor Q)
  refine ⟨p.comp e.symm.toCoalgHom, fun q x => ?_⟩
  change p (e.symm (e (q ⊗ₜ[k] x))) = _
  rw [e.symm_apply_apply]
  rfl

theorem induce [Coalgebra.IsCocomm k B] [IsHopfModuleCoalgebra k B S]
    (hS : Amenable k B S) (hK : Amenable k K K)
    (σ : Q →ₗc[k] B) (i : HopfAlgebraHom (k := k) (H := K) B)
    (θ : Q ⊗[k] K ≃ₗ[k] B) (hθ : ∀ q x, θ (q ⊗ₜ[k] x) = σ q * i x)
    (hi : ∀ x, i x • (1 : S) = Coalgebra.counit (R := k) x • (1 : S))
    (hinj : Function.Injective (fun q => σ q • (1 : S))) : Amenable k B B := by
  obtain ⟨π,hπ⟩ := quotient_exists σ i θ hθ
  have hr (q : Q) : π (σ q) = q := by
    simpa using hπ q 1
  let j : Q →ₗ[k] S := (hopfModuleAction (k := k) (H := B) (M := S)).comp
    ((TensorProduct.mk k B S).flip (1 : S) ∘ₗ σ.toLinearMap)
  have hj (q : Q) : j q = σ q • (1 : S) := rfl
  have inj : Function.Injective j := hinj
  have horb (a : B) : j (π a) = a • (1 : S) := by
    obtain ⟨z,rfl⟩ := θ.surjective a
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_smul]
    | tmul q x =>
      rw [hθ, hπ, map_smul, hj, mul_smul, hi, smul_comm]
  let : SMul B Q := ⟨fun a q => π (a * σ q)⟩
  have hsm (a : B) (q : Q) : j (a • q) = a • j q := by
    change j (π (a * σ q)) = _
    rw [horb, mul_smul, hj]
  let : Module B Q := Function.Injective.module B j.toAddMonoidHom inj hsm
  let : IsScalarTower k B Q := IsScalarTower.of_algebraMap_smul fun r q => inj (by
    rw [hsm, algebraMap_smul, map_smul])
  let g := π.comp ((Bialgebra.mulCoalgHom k B).comp (σ.lTensor B))
  have hg : g.toLinearMap = hopfModuleAction (k := k) (H := B) (M := Q) := by
    ext a q
    rfl
  let : IsHopfModuleCoalgebra k B Q := by
    constructor
    · rw [← hg]; exact CoalgHomClass.counit_comp g
    · rw [← hg]; exact (CoalgHomClass.map_comp_comul g).symm
  have heq : IsHopfModuleMap (H := B) π.toLinearMap := by
    intro a x
    apply inj
    change j (π (a * x)) = j (a • π x)
    rw [horb, hsm, horb, mul_smul]
  let e : CoalgebraNormalBasis k K B Q :=
    ⟨i.toAlgHom, π, heq, σ, hr, θ, hθ, quotientCoalgebraCoaction_normalBasis_tmul π σ i θ hθ hπ⟩
  let d : NormalBasisModule e K B :=
    ⟨i.toAlgHom.toLinearMap, fun x y => map_mul i.toAlgHom x y, θ, hθ⟩
  apply amenable_iff.mpr
  apply d.isAlgebraicallyAmenableModule _ (amenable_iff.mp hK)
  apply isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mpr
  exact amenable (isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mp
    (amenable_iff.mp hS)) j hsm inj ⟨π 1, by rw [horb, one_smul]⟩

end
end ExtensiveAmenability.Orbit
