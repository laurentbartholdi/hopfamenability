/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.PBWLeadingExponents
import Amenability.TensorContraction
import Amenability.SubcoalgebraBasic

/-!
# Exact PBW coalgebra contraction

Contraction is defined using the actual enveloping coproduct and the PBW
coordinate functional. It is not asserted to be an algebra derivation.
-/

open Module
open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]

omit [LinearOrder ι] in
/-- A word splitting consists of two order-preserving subwords. -/
theorem wordSplittings_sublists {w : List ι} {p : List ι × List ι}
    (hp : p ∈ wordSplittings w) : p.1.Sublist w ∧ p.2.Sublist w := by
  induction w generalizing p with
  | nil =>
      simp only [wordSplittings_nil, List.mem_singleton] at hp
      subst p
      exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | cons j w ih =>
      simp only [wordSplittings_cons, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ⟨(ih hq).1.cons_cons j, (ih hq).2.cons j⟩
      · exact ⟨(ih hq).1.cons j, (ih hq).2.cons_cons j⟩

/-- Number of splittings with a specified right subword, counted with
multiplicity. -/
def rightSplittingCount (t w : List ι) : ℕ :=
  ((wordSplittings w).map fun p => if p.2 = t then 1 else 0).sum

@[simp]
theorem rightSplittingCount_nil (w : List ι) : rightSplittingCount ([] : List ι) w = 1 := by
  induction w with
  | nil => simp [rightSplittingCount]
  | cons j w ih =>
      simpa [rightSplittingCount, wordSplittings_cons, List.map_map,
        Function.comp_def] using ih

theorem rightSplittingCount_singleton (i : ι) (w : List ι) :
    rightSplittingCount [i] w = w.count i := by
  induction w with
  | nil => simp [rightSplittingCount]
  | cons j w ih =>
      by_cases hji : j = i
      · subst j
        simp only [rightSplittingCount, wordSplittings_cons, List.map_append,
          List.sum_append, List.map_map, Function.comp_def, List.cons.injEq, true_and]
        change rightSplittingCount [i] w + rightSplittingCount [] w = (i :: w).count i
        simp [ih]
      · simpa [rightSplittingCount, wordSplittings_cons, List.map_map,
          Function.comp_def, List.cons.injEq, hji, Ne.symm hji] using ih

/-- Coordinate of a single-letter ordered PBW monomial. -/
def letterCoordinate (b : Basis ι k L) (i : ι) :
    UniversalEnvelopingAlgebra k L →ₗ[k] k :=
  (orderedMonomialBasis b).coord ⟨[i], by simp⟩

theorem letterCoordinate_ordered (b : Basis ι k L) (i : ι)
    (w : List ι) (hw : w.Pairwise (· ≤ ·)) :
    letterCoordinate b i (pbwMonomial b w) = if w = [i] then 1 else 0 := by
  have hword : pbwMonomial b w = orderedMonomialBasis b ⟨w, hw⟩ := by
    simp [orderedMonomial]
  rw [hword, letterCoordinate]
  simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    Subtype.ext_iff]

/-- The coproduct contracted against the letter coordinate on the right. -/
def letterContraction (b : Basis ι k L) (i : ι) :
    UniversalEnvelopingAlgebra k L →ₗ[k] UniversalEnvelopingAlgebra k L :=
  (TensorProduct.rightContract (letterCoordinate b i)).comp (Coalgebra.comul (R := k))

private theorem splitting_left_monomial (b : Basis ι k L) (i : ι)
    (w : PBWWord ι) {p : List ι × List ι} (hp : p ∈ wordSplittings w.1)
    (hi : p.2 = [i]) :
    pbwMonomial b p.1 =
      exponentMonomialBasis b (pbwWordEquivExponent w - Finsupp.single i 1) := by
  let u : PBWWord ι := ⟨p.1, w.2.sublist (wordSplittings_sublists hp).1⟩
  have hmult : (p.1 : Multiset ι) + {i} = (w.1 : Multiset ι) := by
    change ((p.1 ++ [i] : List ι) : Multiset ι) = (w.1 : Multiset ι)
    rw [← hi]
    exact Quotient.sound (wordSplittings_append_perm hp)
  have hexp : pbwWordEquivExponent u + Finsupp.single i 1 =
      pbwWordEquivExponent w := by
    change Multiset.toFinsupp (p.1 : Multiset ι) + Finsupp.single i 1 =
      Multiset.toFinsupp (w.1 : Multiset ι)
    simpa only [Multiset.toFinsupp_add, Multiset.toFinsupp_singleton] using
      congrArg (fun s : Multiset ι => Multiset.toFinsupp s) hmult
  have hu : pbwWordEquivExponent u =
      pbwWordEquivExponent w - Finsupp.single i 1 := by
    rw [← hexp, add_tsub_cancel_right]
  rw [← hu, exponentMonomialBasis_apply, Equiv.symm_apply_apply]
  rfl

private theorem sum_ite_nsmul {α M : Type*} [AddCommMonoid M]
    (s : List α) (P : α → Prop) [DecidablePred P] (c : M) :
    (s.map (fun a => if P a then c else 0)).sum =
      (s.map (fun a => if P a then (1 : ℕ) else 0)).sum • c := by
  induction s with
  | nil => simp
  | cons a s ih =>
      by_cases ha : P a <;> simp [ha, ih, add_nsmul]

/-- Exact contraction formula on an ordered PBW word. The scalar is its
multiplicity, and no reordering corrections occur in this coproduct formula. -/
theorem letterContraction_ordered (b : Basis ι k L) (i : ι) (w : PBWWord ι) :
    letterContraction b i (orderedMonomial b w) =
      w.1.count i •
        exponentMonomialBasis b (pbwWordEquivExponent w - Finsupp.single i 1) := by
  let c := exponentMonomialBasis b (pbwWordEquivExponent w - Finsupp.single i 1)
  have hterm (p : List ι × List ι) (hp : p ∈ wordSplittings w.1) :
      TensorProduct.rightContract (letterCoordinate b i)
          (pbwMonomial b p.1 ⊗ₜ[k] pbwMonomial b p.2) =
        if p.2 = [i] then c else 0 := by
    rw [TensorProduct.rightContract_tmul,
      letterCoordinate_ordered b i p.2 (w.2.sublist (wordSplittings_sublists hp).2)]
    split_ifs with hi
    · simpa only [one_smul] using splitting_left_monomial b i w hp hi
    · exact zero_smul k _
  change TensorProduct.rightContract (letterCoordinate b i)
      (Coalgebra.comul (R := k) (pbwMonomial b w.1)) = _
  rw [comul_pbwMonomial_wordSplittings, map_list_sum, List.map_map]
  simp only [Function.comp_def]
  rw [
    List.map_congr_left hterm, sum_ite_nsmul]
  exact congrArg (fun n : ℕ => n • c) (rightSplittingCount_singleton i w.1)

/-- Exact exponent-vector version, valid also at multiplicity zero. -/
theorem letterContraction_exponent (b : Basis ι k L) (i : ι) (a : ι →₀ ℕ) :
    letterContraction b i (exponentMonomialBasis b a) =
      a i • exponentMonomialBasis b (a - Finsupp.single i 1) := by
  rw [exponentMonomialBasis_apply, letterContraction_ordered,
    Equiv.apply_symm_apply]
  have hcount := pbwWordEquivExponent_apply (pbwWordEquivExponent.symm a) i
  rw [Equiv.apply_symm_apply] at hcount
  rw [← hcount]

end

end UniversalEnvelopingAlgebra

namespace HopfAmenability

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Any coordinate contraction of the coproduct preserves a subcoalgebra. -/
theorem IsSubcoalgebra.rightContract_comul_mem {S : Submodule k C}
    (hS : IsSubcoalgebra S) (f : C →ₗ[k] k) {c : C} (hc : c ∈ S) :
    TensorProduct.rightContract f (Coalgebra.comul (R := k) c) ∈ S := by
  obtain ⟨z, hz⟩ := hS hc
  rw [← hz, TensorProduct.rightContract_mapIncl]
  exact Subtype.mem _

end HopfAmenability
