/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.OrbitNormal
public import ExtensiveAmenability.OrbitLeading
public import ExtensiveAmenability.Twist

/-! # Amenability from an extensively amenable cocycle and its kernel -/

@[expose] public section

open HopfAmenability Module TensorProduct UniversalEnvelopingAlgebra
namespace ExtensiveAmenability.Orbit
noncomputable section

variable {k L M V : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
local notation "U" => UniversalEnvelopingAlgebra k L
local notation "S" => SymmetricAlgebra k M

def inclusion (K : LieSubalgebra k L) :
    HopfAlgebraHom (k := k) (H := UniversalEnvelopingAlgebra k K) U where
  toAlgHom := pbwMap K.incl
  map_counit := (pbwMapCoalgHom K.incl).counit_comp
  map_comul := (pbwMapCoalgHom K.incl).map_comp_comul

omit [LieRingModule L M] [LieModule k L M] in
theorem stabilizes [Module U S] [IsScalarTower k U S] (K : LieSubalgebra k L)
    (h : ∀ x : K, ι k (x : L) • (1 : S) = 0) (x : UniversalEnvelopingAlgebra k K) :
    inclusion K x • (1 : S) = Coalgebra.counit (R := k) x • (1 : S) := by
  let e := Basis.ofVectorSpace k K
  let : LinearOrder (Basis.ofVectorSpaceIndex k K) := WellOrderingRel.isWellOrder.linearOrder
  let f := ((TensorProduct.mk k U S).flip (1 : S))
  let g := hopfModuleAction (k := k) (H := U) (M := S) ∘ₗ f ∘ₗ (pbwMap K.incl).toLinearMap
  have he : g = (Coalgebra.counit (R := k)).smulRight (1 : S) := by
    apply (orderedMonomialBasis e).ext
    intro w
    rw [orderedMonomialBasis_apply]
    change pbwMap K.incl (pbwMonomial e w.val) • (1 : S) =
      Coalgebra.eps (pbwMonomial e w.val) • (1 : S)
    induction w.val with
    | nil => simp
    | cons a l ih =>
      rw [pbwMonomial_cons, map_mul, mul_smul, ih, pbwMap_iota, smul_comm,
        map_mul, Coalgebra.eps_iota, zero_mul, zero_smul]
      rw [show ι k (K.incl (e a)) • (1 : S) = 0 from h (e a), smul_zero]
  exact DFunLike.congr_fun he x

theorem from_split [LieRing V] [LieAlgebra k V] (K : LieSubalgebra k L) (I : Split K V)
    (hM : LieExtAmenable k L M) (b : L →ₗ[k] M)
    (hb : ∀ x y : L, b ⁅x, y⁆ = ⁅x, b y⁆ - ⁅y, b x⁆)
    (hK : ∀ x : L, x ∈ K ↔ b x = 0) (hKa : LieAmenable k K) : LieAmenable k L := by
  let e := Basis.ofVectorSpace k V
  let a := Basis.ofVectorSpace k K
  let : LinearOrder (Basis.ofVectorSpaceIndex k K) := WellOrderingRel.isWellOrder.linearOrder
  let : LinearOrder (Basis.ofVectorSpaceIndex k V) := WellOrderingRel.isWellOrder.linearOrder
  apply withTwist hM b hb
  intro mod tower coal ha hs
  refine induce ha hKa (I.ueaLinearSectionCoalgHom e a) (inclusion K)
    (I.extensionPBWEquiv e a) (fun _ _ => rfl) (stabilizes K ?_) ?_
  · intro x
    rw [hs, (hK _).mp x.property, map_zero, zero_mul, deriv_one, add_zero]
  · let j := hopfModuleAction (k := k) (H := U) (M := S) ∘ₗ
      (TensorProduct.mk k U S).flip (1 : S) ∘ₗ I.ueaLinearSection e a
    exact orbit_injective b hs I e a hK j (fun _ => rfl)

theorem cocycle (hM : LieExtAmenable k L M) (b : L →ₗ[k] M)
    (hb : ∀ x y : L, b ⁅x, y⁆ = ⁅x, b y⁆ - ⁅y, b x⁆)
    (K : LieSubalgebra k L) (hK : ∀ x : L, x ∈ K ↔ b x = 0)
    (hKa : LieAmenable k K) : LieAmenable k L := by
  obtain ⟨W,hW⟩ := K.toSubmodule.exists_isCompl
  let : LieRing W := {
    toAddCommGroup := inferInstance
    bracket := fun _ _ => 0
    add_lie := fun _ _ _ => (zero_add _).symm
    lie_add := fun _ _ _ => (zero_add _).symm
    lie_self := fun _ => rfl
    leibniz_lie := fun _ _ _ => (zero_add _).symm }
  let : LieAlgebra k W := {
    toModule := inferInstance
    lie_smul := fun r _ _ => (smul_zero r).symm }
  let I : Split K W := ⟨W.prodEquivOfIsCompl K.toSubmodule hW.symm, fun x => zero_add (x : L)⟩
  exact from_split K I hM b hb hK hKa

end
end ExtensiveAmenability.Orbit
