/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.PSZ.Growth

/-! # The Petrogradsky–Shestakov–Zelmanov example

Import this module for the concrete algebra `PSZ.L k p` and `PSZ.main`.
The operators d and v act on coefficients indexed by finite words. On words
of length n with digits below p these are the monomial coefficients of
(k[x]/(x^p)) tensor-powered n times. The identity `PSZ.recursion` reads
v = 1 ⊗ d + x^(p-1) ⊗ v. Recursion on the suffix avoids infinite sums.
-/

@[expose] public section
noncomputable section
namespace HopfAmenability.PSZ

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u
variable (k : Type u) [Field k] (p : ℕ)

/-- The two-generator algebra bundled for the elementary hierarchy. -/
def algebra : LieAlgebraObject k := LieAlgebraObject.of k (L k p)

/-- Over every field of prime characteristic the PSZ algebra witnesses strictness
of the inclusion of elementary in subexponentially amenable Lie algebras. -/
theorem main [Fact p.Prime] [CharP k p] :
    HasSubexponentialLieGrowth k (algebra k p).Carrier ∧
      ¬ IsElementaryLieObject.{u,u,u} (algebra k p) :=
  ⟨growth, outside⟩

end HopfAmenability.PSZ
