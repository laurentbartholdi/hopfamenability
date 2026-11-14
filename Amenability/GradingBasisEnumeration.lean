/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingBasis
import Mathlib.Order.OrderIsoNat

/-! # Enumerating a locally finite homogeneous basis in increasing degree -/

namespace GradedHilbert

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V)

def basisOffset (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, Module.finrank k (G j)

theorem basisOffset_succ (n : ℕ) :
    basisOffset G (n + 1) = basisOffset G n + Module.finrank k (G n) :=
  Finset.sum_range_succ _ _

theorem basisOffset_monotone : Monotone (basisOffset G) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [basisOffset_succ]
  omega

def basisCode (i : homogeneousBasisIndex G) : ℕ := basisOffset G i.1 + i.2.val

theorem basisCode_lt_of_degree_lt {i j : homogeneousBasisIndex G} (h : i.1 < j.1) :
    basisCode G i < basisCode G j := by
  have hi := i.2.isLt
  have hoff := basisOffset_monotone G (show i.1 + 1 ≤ j.1 by omega)
  rw [basisOffset_succ] at hoff
  unfold basisCode
  omega

theorem basisCode_injective : Function.Injective (basisCode G) := by
  intro i j hij
  have hdeg : i.1 = j.1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have := basisCode_lt_of_degree_lt G h; omega
    · have := basisCode_lt_of_degree_lt G h; omega
  cases i with
  | mk n i =>
    cases j with
    | mk m j =>
      dsimp only at hdeg
      subst m
      congr 1
      apply Fin.ext
      change basisOffset G n + i.val = basisOffset G n + j.val at hij
      omega

variable [Infinite (homogeneousBasisIndex G)]

instance infinite_basisCode_range : Infinite (Set.range (basisCode G)) :=
  (Set.infinite_range_of_injective (basisCode_injective G)).to_subtype

def naturalBasisEquiv : ℕ ≃ homogeneousBasisIndex G :=
  (Nat.Subtype.orderIsoOfNat (Set.range (basisCode G))).toEquiv.trans
    (Equiv.ofInjective (basisCode G) (basisCode_injective G)).symm

theorem basisCode_naturalBasisEquiv (n : ℕ) :
    basisCode G (naturalBasisEquiv G n) =
      (Nat.Subtype.orderIsoOfNat (Set.range (basisCode G)) n).val := by
  exact congrArg Subtype.val
    ((Equiv.ofInjective (basisCode G) (basisCode_injective G)).apply_symm_apply _)

theorem naturalBasisEquiv_degree_monotone : Monotone (fun n => (naturalBasisEquiv G n).1) := by
  intro i j hij
  have hcode : basisCode G (naturalBasisEquiv G i) ≤ basisCode G (naturalBasisEquiv G j) := by
    rw [basisCode_naturalBasisEquiv, basisCode_naturalBasisEquiv]
    exact (Nat.Subtype.orderIsoOfNat (Set.range (basisCode G))).monotone hij
  by_contra h
  change ¬ (naturalBasisEquiv G i).1 ≤ (naturalBasisEquiv G j).1 at h
  have := basisCode_lt_of_degree_lt G (show (naturalBasisEquiv G j).1 <
    (naturalBasisEquiv G i).1 by omega)
  omega

variable [DirectSum.Decomposition G] [∀ n, FiniteDimensional k (G n)]

def naturalHomogeneousBasis : Module.Basis ℕ k V :=
  (homogeneousBasis G).reindex (naturalBasisEquiv G).symm

theorem naturalHomogeneousBasis_mem (n : ℕ) :
    naturalHomogeneousBasis G n ∈ G (naturalBasisEquiv G n).1 := by
  simpa only [naturalHomogeneousBasis, Module.Basis.reindex_apply, Equiv.symm_symm] using
    homogeneousBasis_mem G (naturalBasisEquiv G n)

theorem naturalHomogeneousBasis_degree_pos (hG : G 0 = ⊥) (n : ℕ) :
    0 < (naturalBasisEquiv G n).1 := homogeneousBasis_degree_pos G hG _

end

end GradedHilbert
