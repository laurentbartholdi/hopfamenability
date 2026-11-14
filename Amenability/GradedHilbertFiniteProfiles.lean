/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertIncrement
import Mathlib.Data.Fintype.Pi

/-! # Finite weighted profiles inside a finite-dimensional ambient subspace -/

namespace GradedHilbert

noncomputable section

open scoped ENNReal

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

/-- A finite bound on degrees appearing in an actual basis of a subspace.
The subspace need not itself be homogeneous. -/
def degreeSupport (A : Submodule k V) [FiniteDimensional k A] : Finset ℕ := by
  classical
  exact Finset.univ.biUnion fun i =>
    (DirectSum.decompose G (Module.finBasis k A i : V)).support

theorem component_eq_zero_of_not_mem_degreeSupport
    (A : Submodule k V) [FiniteDimensional k A] {j : ℕ}
    (hj : j ∉ degreeSupport G A) {x : V} (hx : x ∈ A) :
    DirectSum.decompose G x j = 0 := by
  classical
  let f : A →ₗ[k] G j := (DirectSum.component k ℕ (fun n => G n) j).comp
    ((DirectSum.decomposeLinearEquiv G).toLinearMap.comp A.subtype)
  have hz : f = 0 := by
    apply (Module.finBasis k A).ext
    intro i
    change DirectSum.decompose G (Module.finBasis k A i : V) j = 0
    apply DFinsupp.notMem_support_iff.mp
    intro hji
    exact hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hji⟩)
  exact LinearMap.congr_fun hz ⟨x, hx⟩

theorem piece_eq_bot_of_not_mem_degreeSupport
    (A S : Submodule k V) [FiniteDimensional k A] (hSA : S ≤ A) {j : ℕ}
    (hj : j ∉ degreeSupport G A) : piece G S j = ⊥ := by
  apply bot_unique
  intro x hx
  apply Subtype.ext
  have hz := component_eq_zero_of_not_mem_degreeSupport G A hj (hSA hx)
  rw [show (G j).subtype x = (x : V) from rfl] at hz
  have hcoe := congrArg (fun z : G j => (z : V)) hz
  rw [DirectSum.decompose_of_mem_same G x.2] at hcoe
  exact hcoe

theorem componentMass_eq_sum_degreeSupport
    (A S : Submodule k V) [FiniteDimensional k A] (hSA : S ≤ A) :
    componentMass G S = ∑ j ∈ degreeSupport G A,
      (2 : ℝ≥0∞)⁻¹ ^ j * Module.finrank k (piece G S j) := by
  classical
  apply tsum_eq_sum
  intro j hj
  rw [piece_eq_bot_of_not_mem_degreeSupport G A S hSA hj, finrank_bot,
    Nat.cast_zero, mul_zero]

/-- Finitely many real masses are possible below a fixed finite-dimensional
ambient space. The bound uses degree vectors, not just ordinary dimensions. -/
theorem finite_realMass_values (A : Submodule k V) [FiniteDimensional k A] :
    Set.Finite {q : ℝ | ∃ (S : Submodule k V) (_ : FiniteDimensional k S),
      S ≤ A ∧ realMass G S = q} := by
  classical
  let I := degreeSupport G A
  let Profile := I → Fin (Module.finrank k A + 1)
  let value : Profile → ℝ := fun p =>
    (∑ j : I, (2 : ℝ≥0∞)⁻¹ ^ (j : ℕ) * ((p j).val : ℝ≥0∞)).toReal
  apply (Set.finite_range value).subset
  rintro q ⟨S, hSfinite, hSA, rfl⟩
  let := hSfinite
  have hdim (j : ℕ) : Module.finrank k (piece G S j) ≤ Module.finrank k A := by
    let f : piece G S j →ₗ[k] A :=
      ((G j).subtype.comp (piece G S j).subtype).codRestrict A (fun x => hSA x.2)
    have hinj : Function.Injective f := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : A => (z : V)) h))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  refine ⟨(fun j => ⟨Module.finrank k (piece G S j), Nat.lt_succ_of_le (hdim j)⟩), ?_⟩
  unfold realMass
  rw [componentMass_eq_sum_degreeSupport G A S hSA]
  dsimp [value]
  congr 1
  change (∑ j : I, (2 : ℝ≥0∞)⁻¹ ^ (j : ℕ) * Module.finrank k (piece G S j)) =
    ∑ j ∈ I, (2 : ℝ≥0∞)⁻¹ ^ j * Module.finrank k (piece G S j)
  exact Finset.sum_coe_sort I
    (fun j => (2 : ℝ≥0∞)⁻¹ ^ j * Module.finrank k (piece G S j))

end

end GradedHilbert
