/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.UniversalEnvelopingGrowth

/-!
# Subexponential growth of commutative algebras

The existing PBW growth theorem applies to the finite-dimensional abelian
Lie algebra spanned by a finite coefficient space. Its enveloping algebra
maps onto the corresponding algebra balls. No new monomial-counting proof
is needed.
-/

@[expose] public section

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} [Field k]

theorem associativeGrowthBall_map
    {A : Type v} [Ring A] [Algebra k A]
    {B : Type w} [Ring B] [Algebra k B]
    (f : A →ₐ[k] B) (P : Submodule k A) (n : ℕ) :
    (associativeGrowthBall k P n).map f.toLinearMap =
      associativeGrowthBall k (P.map f.toLinearMap) n := by
  induction n with
  | zero =>
    simp only [associativeGrowthBall, ← Submodule.one_eq_span, Submodule.map_one]
  | succ n ih =>
    rw [associativeGrowthBall, Submodule.map_sup, Submodule.map_mul, ih,
      associativeGrowthBall]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Finite coefficient spaces in a commutative algebra have subexponential
unital multiplication balls, over an arbitrary field. -/
theorem hasLocallySubexponentialAlgebraGrowth_of_commutative
    {R : Type v} [CommRing R] [Algebra k R] :
    HasLocallySubexponentialAlgebraGrowth (k := k) (A := R) := by
  intro P hP
  let : FiniteDimensional k P := hP
  let L : LieSubalgebra k R := { P with
    lie_mem' := fun {x y} _ _ => by
      change x * y - y * x ∈ P
      rw [mul_comm x y, sub_self]
      exact P.zero_mem }
  let : FiniteDimensional k L := hP
  have hfg : IsFinitelyGeneratedLieAlgebra (k := k) L := by
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule k L).FG)
    refine ⟨s, top_unique ?_⟩
    intro x _
    apply LieSubalgebra.submodule_span_le_lieSpan
    rw [hs]
    trivial
  have hU := (hasSubexponentialLieGrowth_iff_uea k hfg).mp
    (hasSubexponentialLieGrowth_of_finiteDimensional (k := k) (L := L))
  let f : UniversalEnvelopingAlgebra k L →ₐ[k] R :=
    UniversalEnvelopingAlgebra.lift k L.incl
  let P' : Submodule k (UniversalEnvelopingAlgebra k L) :=
    LinearMap.range (UniversalEnvelopingAlgebra.ι k : L →ₗ⁅k⁆ _).toLinearMap
  let : FiniteDimensional k P' := Module.Finite.range _
  have hmap : P'.map f.toLinearMap = P := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      simp [f]
    · intro x hx
      refine ⟨UniversalEnvelopingAlgebra.ι k (⟨x, hx⟩ : L), ⟨⟨x, hx⟩, rfl⟩, ?_⟩
      simp [f]
  intro q hq
  obtain ⟨C, hC, hbound⟩ := hU P' inferInstance q hq
  refine ⟨C, hC, fun n => ?_⟩
  let : FiniteDimensional k (associativeGrowthBall k P' n) :=
    finiteDimensional_associativeGrowthBall (k := k) P' n
  have hdim := Submodule.finrank_map_le f.toLinearMap (associativeGrowthBall k P' n)
  rw [associativeGrowthBall_map, hmap] at hdim
  exact (by exact_mod_cast hdim :
    (sfinrank k (associativeGrowthBall k P n) : ℚ) ≤
      sfinrank k (associativeGrowthBall k P' n)).trans (hbound n)

end

end HopfAmenability
