/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# Finite-dimensional products of subcoalgebras

The product `F * C` is the range of `Submodule.mulMap F C`, so it is
finite-dimensional as soon as `F` and `C` are finite-dimensional.
-/

@[expose] public section

namespace HopfAmenability

universe u v

variable {k : Type u} {H : Type v}
variable [Field k] [Ring H] [Bialgebra k H]

/--
The product of two finite-dimensional subspaces is finite-dimensional.
-/
theorem finiteDimensional_mul
    (F C : Submodule k H)
    [FiniteDimensional k F]
    [FiniteDimensional k C] :
    FiniteDimensional k (F * C : Submodule k H) := by
  rw [← Submodule.mulMap_range F C]
  infer_instance

/--
A convenient local instance form of `finiteDimensional_mul`.
-/
scoped instance finiteDimensional_mul_instance
    (F C : Submodule k H)
    [FiniteDimensional k F]
    [FiniteDimensional k C] :
    FiniteDimensional k (F * C : Submodule k H) :=
  finiteDimensional_mul F C

/--
The multiplication map from `F ⊗ C` onto `F * C`.
-/
theorem mulMap_surjective
    (F C : Submodule k H) :
    Function.Surjective (Submodule.mulMap' F C) :=
  Submodule.mulMap'_surjective F C

end HopfAmenability
