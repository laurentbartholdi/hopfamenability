/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Finsupp.Interval

/-!
# Opposite-monotonicity correlation

The finite estimate is a specialization of Mathlib's four-functions theorem.
The infinite estimate passes through the finite sublattices `Iic a`; the
summability assumptions explicitly justify all limits. In particular, the
upward/downward hypotheses are used on the original lattice, not on sets
truncated and then incorrectly regarded as globally monotone.
-/

namespace ProductMeasureCorrelation

open scoped FinsetFamily Topology
open Filter

variable {α : Type*} [DistribLattice α]

/-- Unnormalized finite correlation for a modular nonnegative weight. -/
theorem finite_antitone_monotone
    (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hmod : ∀ a b, μ a * μ b = μ (a ⊓ b) * μ (a ⊔ b))
    (U D : Set α) (hU : IsUpperSet U) (hD : IsLowerSet D)
    (s : Finset α) (hsinf : InfClosed (s : Set α)) (hssup : SupClosed (s : Set α)) :
    (∑ a ∈ s, (U ∩ D).indicator μ a) * (∑ a ∈ s, μ a) ≤
      (∑ a ∈ s, U.indicator μ a) * (∑ a ∈ s, D.indicator μ a) := by
  classical
  have h := four_functions_theorem ((U ∩ D).indicator μ) μ
    (D.indicator μ) (U.indicator μ)
    (fun a => Set.indicator_nonneg (fun x _ => hμ x) a)
    hμ (fun a => Set.indicator_nonneg (fun x _ => hμ x) a)
    (fun a => Set.indicator_nonneg (fun x _ => hμ x) a) (fun a b => ?_) s s
  · rw [Finset.infs_self.mpr hsinf, Finset.sups_eq_self.mpr hssup] at h
    simpa only [mul_comm] using h
  · by_cases ha : a ∈ U ∩ D
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hD inf_le_left ha.2),
        Set.indicator_of_mem (hU le_sup_left ha.1)]
      exact (hmod a b).le
    · rw [Set.indicator_of_notMem ha, zero_mul]
      exact mul_nonneg (Set.indicator_nonneg (fun x _ => hμ x) _)
        (Set.indicator_nonneg (fun x _ => hμ x) _)

variable [LocallyFiniteOrderBot α] [Nonempty α]

/-- Oppositely monotone events anticorrelate for summable modular weights.
There is no normalization or division in this statement. -/
theorem summable_antitone_monotone
    (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hsum : Summable μ)
    (hmod : ∀ a b, μ a * μ b = μ (a ⊓ b) * μ (a ⊔ b))
    (U D : Set α) (hU : IsUpperSet U) (hD : IsLowerSet D) :
    (∑' a, (U ∩ D).indicator μ a) * (∑' a, μ a) ≤
      (∑' a, U.indicator μ a) * (∑' a, D.indicator μ a) := by
  classical
  have hind (S : Set α) : Summable (S.indicator μ) := hsum.indicator S
  have ht (f : α → ℝ) (hf : Summable f) :
      Tendsto (fun a => ∑ x ∈ Finset.Iic a, f x) atTop (𝓝 (∑' x, f x)) :=
    hf.hasSum.comp tendsto_finset_Iic_atTop_atTop
  apply le_of_tendsto_of_tendsto ((ht _ (hind (U ∩ D))).mul (ht _ hsum))
    ((ht _ (hind U)).mul (ht _ (hind D)))
  exact Filter.Eventually.of_forall fun a => finite_antitone_monotone μ hμ hmod U D hU hD
    (Finset.Iic a) (by
      intro x hx y hy
      exact Finset.mem_Iic.mpr (inf_le_left.trans (Finset.mem_Iic.mp hx)))
    (by
      intro x hx y hy
      exact Finset.mem_Iic.mpr (sup_le (Finset.mem_Iic.mp hx) (Finset.mem_Iic.mp hy)))

/-- The probability version of opposite-monotonicity correlation. -/
theorem probability_antitone_monotone
    (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hsum : Summable μ)
    (htotal : ∑' a, μ a = 1)
    (hmod : ∀ a b, μ a * μ b = μ (a ⊓ b) * μ (a ⊔ b))
    (U D : Set α) (hU : IsUpperSet U) (hD : IsLowerSet D) :
    (∑' a, (U ∩ D).indicator μ a) ≤
      (∑' a, U.indicator μ a) * (∑' a, D.indicator μ a) := by
  simpa only [htotal, mul_one] using
    summable_antitone_monotone μ hμ hsum hmod U D hU hD

section Products

/-- Independent coordinate weights on exponent vectors. -/
def productWeight {n : ℕ} (w : Fin n → ℕ → ℝ) (a : Fin n → ℕ) : ℝ :=
  ∏ i, w i (a i)

theorem productWeight_nonneg {n : ℕ} (w : Fin n → ℕ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (a : Fin n → ℕ) : 0 ≤ productWeight w a :=
  Finset.prod_nonneg (fun i _ => hw i (a i))

/-- Product weights are exactly modular, regardless of the coordinate
distributions. No assumption about the weights being monotone is needed. -/
theorem productWeight_modular {n : ℕ} (w : Fin n → ℕ → ℝ)
    (a b : Fin n → ℕ) :
    productWeight w a * productWeight w b =
      productWeight w (a ⊓ b) * productWeight w (a ⊔ b) := by
  simp only [productWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases le_total (a i) (b i) with h | h
  · simp [Pi.inf_apply, Pi.sup_apply, inf_eq_left.mpr h, sup_eq_right.mpr h]
  · simp [Pi.inf_apply, Pi.sup_apply, inf_eq_right.mpr h, sup_eq_left.mpr h, mul_comm]

/-- A finite product of countable probability weights has sum one, including
the product with zero coordinates. This proves summability as well. -/
theorem hasSum_productWeight : ∀ {n : ℕ} (w : Fin n → ℕ → ℝ),
    (∀ i j, 0 ≤ w i j) → (∀ i, HasSum (w i) 1) → HasSum (productWeight w) 1 := by
  intro n
  induction n with
  | zero =>
      intro w _ _
      simpa [productWeight] using hasSum_unique (productWeight w)
  | succ n ih =>
      intro w hw hs
      have ht := ih (fun i => w i.succ) (fun i j => hw i.succ j) (fun i => hs i.succ)
      have hm := (hs 0).mul ht ((hs 0).summable.mul_of_nonneg ht.summable
        (hw 0) (productWeight_nonneg _ (fun i j => hw i.succ j)))
      apply (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff.mp
      simpa [Function.comp_def, productWeight, Fin.prod_univ_succ,
        Fin.consEquiv, Fin.cons_zero, Fin.cons_succ] using hm

/-- The manuscript's product geometric probability on PBW exponent vectors. -/
def geometricWeight {n : ℕ} (r : Fin n → ℝ) : (Fin n → ℕ) → ℝ :=
  productWeight (fun i j => (1 - r i) * r i ^ j)

theorem hasSum_geometricWeight {n : ℕ} (r : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i < 1) :
    HasSum (geometricWeight r) 1 := by
  apply hasSum_productWeight
  · intro i j
    exact mul_nonneg (sub_nonneg.mpr (h1 i).le) (pow_nonneg (h0 i) j)
  · intro i
    have hi := (hasSum_geometric_of_lt_one (h0 i) (h1 i)).mul_left (1 - r i)
    simpa only [mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt (h1 i)))] using hi

/-- The unnormalized geometric partition function, with its summability
proof. In particular the empty product has partition function one. -/
theorem hasSum_geometricProduct {n : ℕ} (r : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i < 1) :
    HasSum (fun a : Fin n → ℕ => ∏ i, r i ^ a i)
      (∏ i, (1 - r i)⁻¹) := by
  classical
  let c : ℝ := ∏ i, (1 - r i)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => sub_ne_zero.mpr (ne_of_gt (h1 i)))
  have h := (hasSum_geometricWeight r h0 h1).mul_left c⁻¹
  have heq : (fun a : Fin n → ℕ => ∏ i, r i ^ a i) =
      (fun a => c⁻¹ * geometricWeight r a) := by
    funext a
    simp only [geometricWeight, productWeight, Finset.prod_mul_distrib]
    change _ = c⁻¹ * (c * _)
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [← heq] at h
  simpa only [mul_one, c, Finset.prod_inv_distrib] using h

/-- The weighted PBW exponent partition function. This is a statement
about exponent vectors; identifying it with a graded enveloping Hilbert mass
also requires the homogeneous PBW grading theorem. -/
theorem hasSum_weightedExponents {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    HasSum (fun a : Fin n → ℕ => (1 / 2 : ℝ) ^ (∑ i, d i * a i))
      (∏ i, (1 - (1 / 2 : ℝ) ^ d i)⁻¹) := by
  have h := hasSum_geometricProduct (fun i => (1 / 2 : ℝ) ^ d i)
    (fun i => pow_nonneg (by norm_num) _)
    (fun i => pow_lt_one₀ (by norm_num) (by norm_num) (hd i).ne')
  have heq : (fun a : Fin n → ℕ => (1 / 2 : ℝ) ^ (∑ i, d i * a i)) =
      (fun a => ∏ i, ((1 / 2 : ℝ) ^ d i) ^ a i) := by
    funext a
    rw [← Finset.prod_pow_eq_pow_sum]
    simp only [pow_mul]
  rw [heq]
  exact h

/-- Oppositely monotone events anticorrelate under a finite product of
geometric distributions on `ℕ`. All infinite series are summable. -/
theorem geometric_antitone_monotone {n : ℕ} (r : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i < 1)
    (U D : Set (Fin n → ℕ)) (hU : IsUpperSet U) (hD : IsLowerSet D) :
    (∑' a, (U ∩ D).indicator (geometricWeight r) a) ≤
      (∑' a, U.indicator (geometricWeight r) a) *
        (∑' a, D.indicator (geometricWeight r) a) := by
  have hs := hasSum_geometricWeight r h0 h1
  exact probability_antitone_monotone _
    (productWeight_nonneg _ (fun i j =>
      mul_nonneg (sub_nonneg.mpr (h1 i).le) (pow_nonneg (h0 i) j)))
    hs.summable hs.tsum_eq (productWeight_modular _) U D hU hD

/-- The same probability weight on finitely supported exponent vectors. -/
noncomputable def geometricFinsuppWeight {n : ℕ} (r : Fin n → ℝ) (a : Fin n →₀ ℕ) : ℝ :=
  geometricWeight r (Finsupp.equivFunOnFinite a)

theorem hasSum_geometricFinsuppWeight {n : ℕ} (r : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i < 1) :
    HasSum (geometricFinsuppWeight r) 1 :=
  Finsupp.equivFunOnFinite.hasSum_iff.mpr (hasSum_geometricWeight r h0 h1)

theorem geometricFinsupp_antitone_monotone {n : ℕ} (r : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i < 1)
    (U D : Set (Fin n →₀ ℕ)) (hU : IsUpperSet U) (hD : IsLowerSet D) :
    (∑' a, (U ∩ D).indicator (geometricFinsuppWeight r) a) ≤
      (∑' a, U.indicator (geometricFinsuppWeight r) a) *
        (∑' a, D.indicator (geometricFinsuppWeight r) a) := by
  let : DistribLattice (Fin n →₀ ℕ) :=
    { Finsupp.lattice with
      le_sup_inf := fun a b c i => by
        change (a i ⊔ b i) ⊓ (a i ⊔ c i) ≤ a i ⊔ b i ⊓ c i
        exact le_sup_inf }
  have hs := hasSum_geometricFinsuppWeight r h0 h1
  apply probability_antitone_monotone (geometricFinsuppWeight r) ?_
    hs.summable hs.tsum_eq ?_ U D hU hD
  · intro a
    exact productWeight_nonneg _ (fun i j =>
      mul_nonneg (sub_nonneg.mpr (h1 i).le) (pow_nonneg (h0 i) j)) (fun i => a i)
  · intro a b
    simpa only [geometricFinsuppWeight, geometricWeight, productWeight,
      Finsupp.equivFunOnFinite_apply, Finsupp.inf_apply, Finsupp.sup_apply,
      Pi.inf_apply, Pi.sup_apply] using
      productWeight_modular (fun i j => (1 - r i) * r i ^ j) (fun i => a i) (fun i => b i)

end Products

end ProductMeasureCorrelation
