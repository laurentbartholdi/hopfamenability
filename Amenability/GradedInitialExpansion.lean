/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedLowestInitial
import Amenability.GradedExpansion

/-! # Expansion passes from homogeneous pieces to arbitrary finite subspaces

Lowest-degree initial pieces preserve dimension by finite telescoping.
Multiplication by degree-one elements maps each initial piece into the next
initial piece of the product space. Summing the homogeneous expansion bounds
therefore proves the same ordinary dimension bound without a grading
assumption on the test space.
-/

namespace HopfAmenability

noncomputable section

open GradedHilbert

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
variable (G : ℕ → Submodule k H) [DirectSum.Decomposition G]

theorem primitiveProducts_lowestInitial_le (xs : List H)
    (hxs : ∀ x ∈ xs, RaisesDegree G G 1 (LinearMap.mulLeft k x))
    (E : Submodule k H) (n : ℕ) :
    primitiveProducts xs (lowestInitialPiece G E n) ≤
      lowestInitialPiece G (primitiveProducts xs E) (n + 1) := by
  apply primitiveProducts_le
  intro x hx
  exact map_lowestInitialPiece_le G G (LinearMap.mulLeft k x) (hxs x hx) E
    (primitiveProducts xs E) (map_mulLeft_le_primitiveProducts xs x hx E) n

theorem expansion_of_single_degree_expansion (xs : List H)
    (hxs : ∀ x ∈ xs, RaisesDegree G G 1 (LinearMap.mulLeft k x))
    (hexpand : ∀ (n : ℕ) (E : Submodule k H) [FiniteDimensional k E], E ≤ G n →
      3 * Module.finrank k E ≤ 2 * Module.finrank k (primitiveProducts xs E))
    (W : Submodule k H) [FiniteDimensional k W] :
    3 * Module.finrank k W ≤ 2 * Module.finrank k (primitiveProducts xs W) := by
  let F := primitiveProducts xs W
  obtain ⟨N, hN⟩ := exists_lowestInitial_cutoff G W
  have hW := sum_finrank_lowestInitialPiece G W N
  rw [hN, finrank_bot, add_zero] at hW
  have hF := sum_finrank_lowestInitialPiece G F (N + 1)
  rw [Finset.sum_range_succ'] at hF
  have hFbound : (∑ n ∈ Finset.range N, Module.finrank k (lowestInitialPiece G F (n + 1))) ≤
      Module.finrank k F := by omega
  have hpiece (n : ℕ) : 3 * Module.finrank k (lowestInitialPiece G W n) ≤
      2 * Module.finrank k (lowestInitialPiece G F (n + 1)) :=
    (hexpand n (lowestInitialPiece G W n) (lowestInitialPiece_le G W n)).trans
      (Nat.mul_le_mul_left 2 (Submodule.finrank_mono
        (primitiveProducts_lowestInitial_le G xs hxs W n)))
  have hsum : 3 * (∑ n ∈ Finset.range N, Module.finrank k (lowestInitialPiece G W n)) ≤
      2 * (∑ n ∈ Finset.range N, Module.finrank k (lowestInitialPiece G F (n + 1))) := by
    simpa only [Finset.mul_sum] using Finset.sum_le_sum (fun n (_ : n ∈ Finset.range N) => hpiece n)
  rw [hW] at hsum
  exact hsum.trans (Nat.mul_le_mul_left 2 hFbound)

end

end HopfAmenability
