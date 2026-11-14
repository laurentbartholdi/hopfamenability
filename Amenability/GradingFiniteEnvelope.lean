/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingBasis
import Amenability.GradedHilbertFiniteProfiles
import Amenability.GradedTruncation

/-! # Finite intrinsic degree envelopes -/

namespace GradedHilbert

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

def degreeLE (m : ℕ) : Submodule k V := ⨆ i : Fin (m + 1), G i.val

omit [DirectSum.Decomposition G] in
theorem piece_le_degreeLE {m n : ℕ} (hn : n ≤ m) : G n ≤ degreeLE G m :=
  le_iSup (fun i : Fin (m + 1) => G i.val) ⟨n, by omega⟩

theorem degreeLE_isHomogeneous (m : ℕ) : (degreeLE G m).IsHomogeneous G := by
  intro n x hx
  rw [degreeLE] at hx
  refine Submodule.iSup_induction (fun i : Fin (m + 1) => G i.val)
    (motive := fun y => (DirectSum.decompose G y n : V) ∈ degreeLE G m) hx ?_ ?_ ?_
  · intro i y hy
    by_cases hi : i.val = n
    · rw [← hi, DirectSum.decompose_of_mem_same G hy]
      exact piece_le_degreeLE G (by omega) hy
    · rw [DirectSum.decompose_of_mem_ne G hy hi]
      exact Submodule.zero_mem _
  · simp
  · intro x y hx hy
    simpa using (degreeLE G m).add_mem hx hy

theorem component_eq_zero_of_mem_degreeLE {m n : ℕ} (hn : m < n) {x : V}
    (hx : x ∈ degreeLE G m) : (DirectSum.decompose G x n : V) = 0 := by
  refine Submodule.iSup_induction (fun i : Fin (m + 1) => G i.val)
    (motive := fun y => (DirectSum.decompose G y n : V) = 0) hx ?_ ?_ ?_
  · intro i y hy
    exact DirectSum.decompose_of_mem_ne G hy (by omega)
  · simp
  · intro x y hx hy
    simpa using congrArg₂ (· + ·) hx hy

theorem degreeGE_inf_degreeLE {N m : ℕ} (hm : m < N) : degreeGE G N ⊓ degreeLE G m = ⊥ := by
  apply bot_unique
  intro x hx
  apply (Submodule.mem_bot k).mpr
  apply (DirectSum.decompose G).injective
  ext n
  by_cases hn : n < N
  · simpa using decompose_eq_zero_of_mem_degreeGE G hn hx.1
  · simpa using component_eq_zero_of_mem_degreeLE G (n := n) (by omega : m < n) hx.2

theorem injOn_degreeLE_of_ker_le_degreeGE {W : Type*} [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) {N m : ℕ} (hf : f.ker ≤ degreeGE G N) (hm : m < N) :
    Set.InjOn f (degreeLE G m) := by
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  have hxy0 : x - y ∈ degreeGE G N ⊓ degreeLE G m :=
    ⟨hf (by change f (x - y) = 0; rw [map_sub, hxy, sub_self]),
      (degreeLE G m).sub_mem hx hy⟩
  rw [degreeGE_inf_degreeLE G hm] at hxy0
  exact hxy0

omit [DirectSum.Decomposition G] in
instance finiteDimensional_degreeLE [∀ n, FiniteDimensional k (G n)] (m : ℕ) :
    FiniteDimensional k (degreeLE G m) := by unfold degreeLE; infer_instance

theorem exists_le_degreeLE (E : Submodule k V) [FiniteDimensional k E] :
    ∃ m, E ≤ degreeLE G m := by
  classical
  refine ⟨(degreeSupport G E).sup id, ?_⟩
  intro x hx
  rw [← DirectSum.sum_support_decompose G x]
  apply Submodule.sum_mem
  intro j hj
  have hjE : j ∈ degreeSupport G E := by
    by_contra h
    have hz := component_eq_zero_of_not_mem_degreeSupport G E h hx
    exact (DFinsupp.mem_support_iff.mp hj) hz
  exact piece_le_degreeLE G (Finset.le_sup (f := id) hjE) (DirectSum.decompose G x j).2

theorem degreeLE_eq_span_basis {ι : Type*} (b : Module.Basis ι k V) (d : ι → ℕ)
    (hb : ∀ i, b i ∈ G (d i)) (m : ℕ) :
    degreeLE G m = Submodule.span k {x | ∃ i, d i ≤ m ∧ b i = x} := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro n x hx
    let P := componentProjection G n.val
    have hsum := congrArg P (b.linearCombination_repr x)
    have hPx : P x = x := DirectSum.decompose_of_mem_same G hx
    rw [hPx] at hsum
    rw [← hsum]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    by_cases hi : d i = n.val
    · have hPi : P (b i) = b i := by
        change (DirectSum.decompose G (b i) n.val : V) = b i
        rw [← hi]
        exact DirectSum.decompose_of_mem_same G (hb i)
      rw [hPi]
      exact Submodule.subset_span ⟨i, by omega, rfl⟩
    · have hPi : P (b i) = 0 := DirectSum.decompose_of_mem_ne G (hb i) hi
      rw [hPi]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact piece_le_degreeLE G hi (hb i)

end

end GradedHilbert
