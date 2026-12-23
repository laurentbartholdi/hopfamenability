/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.CutKernel

/-! # The explicit witness for Theorem H -/

@[expose] public section

namespace ExtensiveAmenability.Example
noncomputable section

open MatrixLie Words

universe u
variable (k : Type u) [Field k]

/-- Elementary matrices over the shift algebra of the exponential Toeplitz
word, modulo the centre of the Lie algebra they generate. -/
abbrev Witness := model k exponential

/-- The same explicit algebra works over any field, including characteristic
two and characteristic five. The generator space is `MatrixLie.F k Words.exponential`. -/
theorem properties : LieAlgebra.IsSimple k (Witness k) ∧ LieAmenable k (Witness k) ∧
    FinitelyGeneratedExponentialGrowth k (Witness k) :=
  ⟨model_simple k _ exponential_toeplitz exponential_aperiodic,
    Finitary.amenable k _ exponential_toeplitz, model_exp k⟩

end
end ExtensiveAmenability.Example
