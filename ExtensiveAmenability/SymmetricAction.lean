/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Defs
public import Mathlib.Algebra.Lie.OfAssociative

set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false

/-!
# The induced action on the symmetric algebra

The defining properties of `symAction` and `smashAction`, and uniqueness of the
action used in `LieExtAmenable`.
-/

@[expose] public section

open Module TensorProduct

namespace ExtensiveAmenability

universe u v w

section Symmetric

variable {k : Type u} {A : Type v} {M : Type w} [Field k]
variable [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]

/-- `(r # a) · s = r (a · s)`. -/
@[simp]
theorem smashAction_tmul
    (ρ : A →ₗ[k] SymmetricAlgebra k M →ₗ[k] SymmetricAlgebra k M)
    (r s : SymmetricAlgebra k M) (a : A) :
    smashAction ρ (r ⊗ₜ a) s = r * ρ a s := by
  simp [smashAction]

variable [Coalgebra k A] [Coalgebra.IsCocomm k A] (act : A →ₗ[k] M →ₗ[k] M)

/-- `a · ι(m) = ι(a m)`. -/
@[simp]
theorem symAction_ι (a : A) (m : M) :
    symAction act a (SymmetricAlgebra.ι k M m) = SymmetricAlgebra.ι k M (act a m) := by
  simp [symAction]

/-- `a · 1 = ε(a)`. -/
@[simp]
theorem symAction_one (a : A) :
    symAction act a 1 = algebraMap k _ (Coalgebra.counit (R := k) a) := by
  simp [symAction]

/-- `a · (s t) = ∑ (a₍₁₎ · s) (a₍₂₎ · t)`. -/
theorem symAction_mul (a : A) (s t : SymmetricAlgebra k M) :
    symAction act a (s * t) = LinearMap.mul' k _
      (TensorProduct.map ((symAction act).flip s) ((symAction act).flip t)
        (Coalgebra.comul (R := k) a)) := by
  simp [symAction, LinearMap.convMul_def]

end Symmetric

section Lie

-- In this version of Mathlib the commutator bracket is a local instance.
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {k : Type u} {L : Type v} {M : Type w} [Field k]
variable [LieRing L] [LieAlgebra k L] [AddCommGroup M] [Module k M]

/-- An action of `U(L)` on `Sym(M)` for which `L` acts by derivations is determined
by its values on `M`. -/
theorem ueaAction_ext
    (ρ σ : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k (SymmetricAlgebra k M))
    (h : ∀ (x : L) (m : M),
      ρ (UniversalEnvelopingAlgebra.ι k x) (SymmetricAlgebra.ι k M m) =
        σ (UniversalEnvelopingAlgebra.ι k x) (SymmetricAlgebra.ι k M m))
    (hρ : ∀ (x : L) (s t : SymmetricAlgebra k M),
      ρ (UniversalEnvelopingAlgebra.ι k x) (s * t) =
        ρ (UniversalEnvelopingAlgebra.ι k x) s * t +
          s * ρ (UniversalEnvelopingAlgebra.ι k x) t)
    (hσ : ∀ (x : L) (s t : SymmetricAlgebra k M),
      σ (UniversalEnvelopingAlgebra.ι k x) (s * t) =
        σ (UniversalEnvelopingAlgebra.ι k x) s * t +
          s * σ (UniversalEnvelopingAlgebra.ι k x) t) :
    ρ = σ := by
  have one : ∀ τ : UniversalEnvelopingAlgebra k L →ₐ[k]
        Module.End k (SymmetricAlgebra k M),
      (∀ (x : L) (s t : SymmetricAlgebra k M),
        τ (UniversalEnvelopingAlgebra.ι k x) (s * t) =
          τ (UniversalEnvelopingAlgebra.ι k x) s * t +
            s * τ (UniversalEnvelopingAlgebra.ι k x) t) →
      ∀ x, τ (UniversalEnvelopingAlgebra.ι k x) 1 = 0 := by
    intro τ hτ x
    simpa using hτ x 1 1
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro s
  change ρ (UniversalEnvelopingAlgebra.ι k x) s =
    σ (UniversalEnvelopingAlgebra.ι k x) s
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, one ρ hρ, one σ hσ]
  | ι m => exact h x m
  | mul a b ha hb => rw [hρ, hσ, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Lie

end ExtensiveAmenability
