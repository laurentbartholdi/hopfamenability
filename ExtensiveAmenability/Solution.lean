/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Bridge
public import ExtensiveAmenability.Hierarchy
public import ExtensiveAmenability.TheoremF
public import ExtensiveAmenability.Adjoint
public import ExtensiveAmenability.Involvement
public import ExtensiveAmenability.TheoremH

/-! # Extensive amenability of algebras -/

set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false

@[expose] public section

open Module TensorProduct

namespace ExtensiveAmenability

universe u v w x

section Hopf

variable {k : Type u} {A : Type v} [Field k]
variable [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]

/-- **Proposition B.** Locally finite modules are extensively amenable. -/
theorem propositionB {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M]
    (hM : ∀ V : Submodule k M, FiniteDimensional k V →
      ∃ W : Submodule A M, V ≤ W.restrictScalars k ∧ FiniteDimensional k W) :
    ExtAmenable k A M :=
  Bridge.propositionB hM

/-- **Theorem C.** Nonzero extensively amenable modules are amenable. -/
theorem theoremC {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [Nontrivial M] (hM : ExtAmenable k A M) :
    Amenable k A M :=
  Bridge.theoremC hM

/-- **Theorem D.** For a cocommutative Hopf algebra `A`, the following are
equivalent: `A` is amenable; every `A`-module (in the universe of `A`) is
extensively amenable; the regular module is extensively amenable. -/
theorem theoremD : List.TFAE
    [Amenable k A A,
     ∀ (M : Type v) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M],
       ExtAmenable k A M,
     ExtAmenable k A A] :=
  Bridge.theoremD

/-- **Theorem D**, (1) ⇒ (2) without restriction on the universe of the module. -/
theorem theoremD_module {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (hA : Amenable k A A) : ExtAmenable k A M :=
  Bridge.theoremD_module hA

/-- **Theorem E.** For an exact sequence `0 → M → N → P → 0`, the module `N` is
extensively amenable if and only if `M` and `P` are. -/
theorem theoremE {M : Type w} {N : Type w} {P : Type w}
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    (i : M →ₗ[A] N) (p : N →ₗ[A] P) (hi : Function.Injective i)
    (hip : Function.Exact i p) (hp : Function.Surjective p) :
    ExtAmenable k A N ↔ ExtAmenable k A M ∧ ExtAmenable k A P :=
  Bridge.theoremE i p hi hip hp

end Hopf

/-- **Theorem F.** Over every field `k`, the permutation `k[G]`-module `k[X]` is
extensively amenable if and only if the `G`-set `X` is; both conditions are
moreover equivalent to amenability of the affine action of `ℤ^(X) ⋊ G`. -/
theorem theoremF (k : Type u) [Field k] (G : Type v) (X : Type w) [Group G]
    [MulAction G X] : List.TFAE
    [ExtAmenableAct (Representation.ofMulAction k G X).asAlgebraHom.toLinearMap,
     ExtAmenableAction G X,
     AffineLampAmenable G X] :=
  PolynomialAction.equivalences k G X

section Lie

variable {k : Type u} {L : Type v} [Field k] [LieRing L] [LieAlgebra k L]

/-- **Theorem G.** If a cocycle `b` with values in an extensively amenable
`L`-module has an amenable kernel `K`, then `L` is amenable. -/
theorem theoremG {M : Type w} [AddCommGroup M] [Module k M]
    [LieRingModule L M] [LieModule k L M] (hM : LieExtAmenable k L M)
    (b : L →ₗ[k] M) (hb : ∀ x y : L, b ⁅x, y⁆ = ⁅x, b y⁆ - ⁅y, b x⁆)
    (K : LieSubalgebra k L) (hK : ∀ x : L, x ∈ K ↔ b x = 0)
    (hKa : LieAmenable k K) : LieAmenable k L :=
  Orbit.cocycle hM b hb K hK hKa

/-- **Theorem D (4).** A Lie algebra is amenable if and only if its adjoint module
is extensively amenable. -/
theorem theoremD_adjoint : LieAmenable k L ↔ LieExtAmenable k L L :=
  adjoint_iff

end Lie

section Growth

variable (k : Type u) [Field k]

/-- **Theorem H.** Over every field there is a finitely generated simple amenable
Lie algebra of exponential growth. -/
theorem theoremH : ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra k L),
    LieAlgebra.IsSimple k L ∧ LieAmenable k L ∧
      FinitelyGeneratedExponentialGrowth k L :=
  ⟨Example.Witness k, inferInstance, inferInstance, Example.properties k⟩

/-- **Corollary I**, the inclusion `EL ⊆ SL`. -/
theorem corollaryI_EL_le_SL (L : Type u) [LieRing L] [LieAlgebra k L]
    (hL : EL k L) : SL k L :=
  Hierarchy.EL_le_SL k L hL

/-- **Corollary I**, strictness of `EL ⊆ SL`, over every field. -/
theorem corollaryI_EL_ne_SL :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra k L), SL k L ∧ ¬ EL k L :=
  Involvement.strict_elementary k

/-- **Corollary I**, the inclusion `SL ⊆ AL` in the class of amenable algebras. -/
theorem corollaryI_SL_le_AL (L : Type u) [LieRing L] [LieAlgebra k L]
    (hL : SL k L) : LieAmenable k L :=
  Hierarchy.SL_le_AL k L hL

/-- **Corollary I**, strictness of `SL ⊆ AL`, over every field. -/
theorem corollaryI_SL_ne_AL :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra k L), LieAmenable k L ∧ ¬ SL k L :=
  by
  obtain ⟨L, l, a, hs, ha, he⟩ := theoremH k
  exact ⟨L, l, a, ha, Involvement.outside_SL hs he⟩

end Growth

end ExtensiveAmenability
