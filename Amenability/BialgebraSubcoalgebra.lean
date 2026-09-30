/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Amenability.SubcoalgebraBasic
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
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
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
# Products of subcoalgebras in a bialgebra

Mathlib already equips `Submodule k H` with multiplication:
`F * C` is the span of products `f * c`.

This file proves that the product of two subcoalgebras is again a
subcoalgebra.
-/

@[expose] public section

open scoped TensorProduct

namespace HopfAmenability

universe u v

variable {k : Type u} {H : Type v}
variable [Field k] [Ring H] [Bialgebra k H]

/--
If
`x ∈ A ⊗ B` and `y ∈ C ⊗ D`
inside `H ⊗ H`, then
`x * y ∈ (A * C) ⊗ (B * D)`.

Here tensor-product subspaces are represented as ranges of `mapIncl`.
-/
theorem range_mapIncl_mul_mem
    (A B C D : Submodule k H)
    {x y : H ⊗[k] H}
    (hx : x ∈ LinearMap.range (TensorProduct.mapIncl A B))
    (hy : y ∈ LinearMap.range (TensorProduct.mapIncl C D)) :
    x * y ∈
      LinearMap.range
        (TensorProduct.mapIncl
          (A * C : Submodule k H)
          (B * D : Submodule k H)) := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
      induction v using TensorProduct.inductionOn with
      | tmul c d =>
          refine
            ⟨⟨a.1 * c.1, Submodule.mul_mem_mul a.2 c.2⟩ ⊗ₜ[k]
                ⟨b.1 * d.1, Submodule.mul_mem_mul b.2 d.2⟩, ?_⟩
          simp [TensorProduct.mapIncl, Algebra.TensorProduct.tmul_mul_tmul]
      | add v w hv hw =>
          rw [map_add, mul_add]
          exact add_mem hv hw
  | add u v hu hv =>
      rw [map_add, add_mul]
      exact add_mem hu hv

/--
The product of two subcoalgebras of a bialgebra is a subcoalgebra.
-/
theorem IsSubcoalgebra.mul
    {F C : Submodule k H}
    (hF : IsSubcoalgebra (k := k) F)
    (hC : IsSubcoalgebra (k := k) C) :
    IsSubcoalgebra (k := k) (F * C : Submodule k H) := by
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro f hf c hc
    rw [Bialgebra.comul_mul]
    exact range_mapIncl_mul_mem F F C C (hF hf) (hC hc)
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

/--
Multiplication of subcoalgebras is monotone in both variables.
-/
theorem subcoalgebra_mul_mono
    {F F' C C' : Submodule k H}
    (hFF' : F ≤ F') (hCC' : C ≤ C') :
    F * C ≤ F' * C' :=
  Submodule.smul_mono hFF' hCC'

end HopfAmenability
