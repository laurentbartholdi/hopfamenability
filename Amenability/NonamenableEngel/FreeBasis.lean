/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingBasisEnumeration
import Amenability.FreeLieGrading
import Amenability.FreeLieEngel

/-! # A degree-ordered homogeneous basis for the rational free Lie algebra -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

abbrev FreeLie := FreeLieAlgebra ℚ (Fin 4)

abbrev freeGrading := FreeLieAlgebra.wordGrading ℚ (Fin 4)

def freeAdWord (n : ℕ) : FreeLie :=
  ((fun z => ⁅FreeLieAlgebra.of ℚ (0 : Fin 4), z⁆)^[n])
    (FreeLieAlgebra.of ℚ (1 : Fin 4))

theorem freeAdWord_ne_zero (n : ℕ) : freeAdWord n ≠ 0 := by
  let f : FreeLie →ₗ⁅ℚ⁆ FreeLieAlgebra ℚ (Fin 2) :=
    FreeLieAlgebra.lift ℚ (fun i => FreeLieAlgebra.of ℚ (if i = 0 then 0 else 1))
  intro h
  have hm := congrArg f h
  rw [map_zero] at hm
  unfold freeAdWord at hm
  rw [FreeLieAlgebra.map_iterate_ad] at hm
  simp only [f, FreeLieAlgebra.lift_of_apply, ite_true, show (1 : Fin 4) ≠ 0 by decide,
    ite_false] at hm
  exact FreeLieAlgebra.iterate_ad_of_ne_zero ℚ n hm

theorem freeAdWord_mem (n : ℕ) : freeAdWord n ∈ freeGrading (n + 1) := by
  induction n with
  | zero => exact FreeLieAlgebra.of_mem_wordGrading 1
  | succ n hn =>
    have h := SetLike.GradedBracket.bracket_mem
      (FreeLieAlgebra.of_mem_wordGrading (k := ℚ) (0 : Fin 4)) hn
    change ⁅FreeLieAlgebra.of ℚ (0 : Fin 4), freeAdWord n⁆ ∈ freeGrading (1 + (n + 1)) at h
    simpa only [freeAdWord, Function.iterate_succ_apply', Nat.add_comm] using h

theorem freeGrading_finrank_pos (n : ℕ) : 0 < Module.finrank ℚ (freeGrading (n + 1)) := by
  have : Nontrivial (freeGrading (n + 1)) :=
    ⟨⟨⟨freeAdWord n, freeAdWord_mem n⟩, 0, fun h => freeAdWord_ne_zero n
      (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

instance infinite_freeBasisIndex : Infinite (GradedHilbert.homogeneousBasisIndex freeGrading) := by
  let f : ℕ → GradedHilbert.homogeneousBasisIndex freeGrading :=
    fun n => ⟨n + 1, ⟨0, freeGrading_finrank_pos n⟩⟩
  apply Infinite.of_injective f
  intro n m h
  have hnm := congrArg Sigma.fst h
  change n + 1 = m + 1 at hnm
  omega

/-- The actual homogeneous basis, enumerated by nondecreasing degree. -/
def freeBasis : Module.Basis ℕ ℚ FreeLie := GradedHilbert.naturalHomogeneousBasis freeGrading

def freeBasisDegree (n : ℕ) : ℕ := (GradedHilbert.naturalBasisEquiv freeGrading n).1

theorem freeBasis_mem (n : ℕ) : freeBasis n ∈ freeGrading (freeBasisDegree n) :=
  GradedHilbert.naturalHomogeneousBasis_mem freeGrading n

theorem freeBasisDegree_pos (n : ℕ) : 0 < freeBasisDegree n :=
  GradedHilbert.naturalHomogeneousBasis_degree_pos freeGrading FreeLieAlgebra.wordGrading_zero n

theorem freeBasisDegree_monotone : Monotone freeBasisDegree :=
  GradedHilbert.naturalBasisEquiv_degree_monotone freeGrading

end

end HopfAmenability.NonamenableEngel
