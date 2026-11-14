/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.WeightedPolynomialInitial
import Amenability.ProductMeasureCorrelation

/-!
# Density from opposite monotonicity of initial exponents

All masses are actual weighted component dimensions. Normalized geometric
probabilities are connected to those masses by the proved pivot-count theorem.
-/

namespace WeightedPolynomialDensity

noncomputable section

open scoped ENNReal
open ProductMeasureCorrelation

variable {n : ℕ} (d : Fin n → ℕ)

def normalizer : ℝ := ∏ i, (1 - (1 / 2 : ℝ) ^ d i)

def probabilityWeight : (Fin n →₀ ℕ) → ℝ :=
  geometricFinsuppWeight (fun i => (1 / 2 : ℝ) ^ d i)

def probability (S : Set (Fin n →₀ ℕ)) : ℝ := ∑' a, S.indicator (probabilityWeight d) a

theorem normalizer_pos (hd : ∀ i, 0 < d i) : 0 < normalizer d := by
  apply Finset.prod_pos
  intro i _
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (hd i).ne')

theorem probabilityWeight_nonneg (a : Fin n →₀ ℕ) : 0 ≤ probabilityWeight d a := by
  change 0 ≤ ∏ i, (1 - (1 / 2 : ℝ) ^ d i) * ((1 / 2 : ℝ) ^ d i) ^ a i
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    (pow_nonneg (pow_nonneg (by norm_num) _) _)

theorem hasSum_probabilityWeight (hd : ∀ i, 0 < d i) : HasSum (probabilityWeight d) 1 :=
  hasSum_geometricFinsuppWeight _ (fun _ => pow_nonneg (by norm_num) _)
    (fun i => pow_lt_one₀ (by norm_num) (by norm_num) (hd i).ne')

theorem probability_nonneg (S : Set (Fin n →₀ ℕ)) : 0 ≤ probability d S :=
  tsum_nonneg (fun a => Set.indicator_nonneg (fun x _ => probabilityWeight_nonneg d x) a)

theorem probability_mono (hd : ∀ i, 0 < d i) {S T : Set (Fin n →₀ ℕ)} (hST : S ⊆ T) :
    probability d S ≤ probability d T := by
  apply ((hasSum_probabilityWeight d hd).summable.indicator S).tsum_le_tsum
    ?_ ((hasSum_probabilityWeight d hd).summable.indicator T)
  intro a
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hST ha)]
  · rw [Set.indicator_of_notMem ha]
    exact Set.indicator_nonneg (fun x _ => probabilityWeight_nonneg d x) a

theorem probabilityWeight_eq (a : Fin n →₀ ℕ) :
    probabilityWeight d a = normalizer d * (1 / 2 : ℝ) ^ Finsupp.weight d a := by
  simp only [probabilityWeight, geometricFinsuppWeight, geometricWeight, productWeight,
    Finsupp.equivFunOnFinite_apply, Finset.prod_mul_distrib, normalizer]
  congr 1
  simp only [Finsupp.weight_apply, nsmul_eq_mul]
  rw [Finsupp.sum_fintype]
  swap
  · intro i
    simp
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm]
  norm_cast

/-- The real probability sums are explicitly summable before `ofReal`
is interchanged with an infinite sum. -/
theorem ofReal_probability (hd : ∀ i, 0 < d i) (S : Set (Fin n →₀ ℕ)) :
    ENNReal.ofReal (probability d S) = ∑' a : S, ENNReal.ofReal (probabilityWeight d a) := by
  rw [probability, ENNReal.ofReal_tsum_of_nonneg
    (fun a => Set.indicator_nonneg (fun x _ => probabilityWeight_nonneg d x) a)
    ((hasSum_probabilityWeight d hd).summable.indicator S),
    tsum_subtype S (fun a => ENNReal.ofReal (probabilityWeight d a))]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ S <;> simp only [Set.indicator, ha, ite_true, ite_false, ENNReal.ofReal_zero]

variable {k : Type*} [Field k]

abbrev mass (S : Submodule k (MvPolynomial (Fin n) k)) : ℝ≥0∞ :=
  GradedHilbert.componentMass (MvPolynomial.weightedHomogeneousSubmodule k d) S

/-- Normalized pivot probability is exactly normalized Hilbert mass. -/
theorem ofReal_probability_initial (m : MonomialOrder (Fin n)) (hd : ∀ i, 0 < d i)
    (S : Submodule k (MvPolynomial (Fin n) k)) (hS : MonomialOrder.WeightedComponentsClosed d S) :
    ENNReal.ofReal (probability d (m.initialExponents S)) =
      ENNReal.ofReal (normalizer d) * mass d S := by
  rw [ofReal_probability d hd]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  simp_rw [probabilityWeight_eq d, ENNReal.ofReal_mul (normalizer_pos d hd).le,
    ENNReal.ofReal_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num), hhalf]
  rw [ENNReal.tsum_mul_left, ← m.componentMass_eq_tsum_initial d (fun i => (hd i).ne') S hS]

/-- The denominator is the mass of the rank-one ambient algebra. -/
theorem normalizer_mul_mass_top (m : MonomialOrder (Fin n)) (hd : ∀ i, 0 < d i) :
    ENNReal.ofReal (normalizer d) * mass d (⊤ : Submodule k (MvPolynomial (Fin n) k)) = 1 := by
  have h := ofReal_probability_initial d m hd (⊤ : Submodule k (MvPolynomial (Fin n) k))
    (fun _ _ _ => Submodule.mem_top)
  rw [MonomialOrder.initialExponents_top, probability, Set.indicator_univ,
    (hasSum_probabilityWeight d hd).tsum_eq, ENNReal.ofReal_one] at h
  exact h.symm

theorem mass_top_eq (m : MonomialOrder (Fin n)) (hd : ∀ i, 0 < d i) :
    mass d (⊤ : Submodule k (MvPolynomial (Fin n) k)) =
      (ENNReal.ofReal (normalizer d))⁻¹ := by
  let A := ENNReal.ofReal (normalizer d)
  let B := mass d (⊤ : Submodule k (MvPolynomial (Fin n) k))
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr (normalizer_pos d hd)).ne'
  have hAB : A * B = 1 := normalizer_mul_mass_top d m hd
  calc
    B = (A⁻¹ * A) * B := by rw [ENNReal.inv_mul_cancel hA0 ENNReal.ofReal_ne_top, one_mul]
    _ = A⁻¹ * (A * B) := mul_assoc _ _ _
    _ = A⁻¹ := by rw [hAB, mul_one]

theorem mass_top_ne_zero (m : MonomialOrder (Fin n)) (hd : ∀ i, 0 < d i) :
    mass d (⊤ : Submodule k (MvPolynomial (Fin n) k)) ≠ 0 := by
  rw [mass_top_eq d m hd]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top

theorem mass_top_ne_top (m : MonomialOrder (Fin n)) (hd : ∀ i, 0 < d i) :
    mass d (⊤ : Submodule k (MvPolynomial (Fin n) k)) ≠ ⊤ := by
  rw [mass_top_eq d m hd]
  exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (normalizer_pos d hd)).ne'

/-- Rank-one weighted density for component-closed subspaces whose pivot
sets have opposite monotonicity. No density inequality is assumed. -/
theorem mass_inf_mul_mass_top_le (m : MonomialOrder (Fin n)) (hd : ∀ i, 0 < d i)
    (J C : Submodule k (MvPolynomial (Fin n) k))
    (hJ : MonomialOrder.WeightedComponentsClosed d J)
    (hC : MonomialOrder.WeightedComponentsClosed d C)
    (hup : IsUpperSet (m.initialExponents J)) (hdown : IsLowerSet (m.initialExponents C)) :
    mass d (J ⊓ C) * mass d (⊤ : Submodule k (MvPolynomial (Fin n) k)) ≤
      mass d J * mass d C := by
  have hJC : MonomialOrder.WeightedComponentsClosed d (J ⊓ C) :=
    fun j p hp => ⟨hJ j p hp.1, hC j p hp.2⟩
  have hcorr : probability d (m.initialExponents J ∩ m.initialExponents C) ≤
      probability d (m.initialExponents J) * probability d (m.initialExponents C) :=
    geometricFinsupp_antitone_monotone _ (fun _ => pow_nonneg (by norm_num) _)
      (fun i => pow_lt_one₀ (by norm_num) (by norm_num) (hd i).ne') _ _ hup hdown
  have hp := (probability_mono d hd (m.initialExponents_inf_subset J C)).trans hcorr
  have he := ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.ofReal_mul (probability_nonneg d _),
    ofReal_probability_initial d m hd (J ⊓ C) hJC,
    ofReal_probability_initial d m hd J hJ,
    ofReal_probability_initial d m hd C hC] at he
  let A := ENNReal.ofReal (normalizer d)
  let B := mass d (⊤ : Submodule k (MvPolynomial (Fin n) k))
  have hAB : A * B = 1 := normalizer_mul_mass_top d m hd
  have hm : (A * mass d (J ⊓ C)) * (B * B) ≤
      ((A * mass d J) * (A * mass d C)) * (B * B) := by
    gcongr
  calc
    mass d (J ⊓ C) * B = (A * mass d (J ⊓ C)) * (B * B) := by
      rw [show (A * mass d (J ⊓ C)) * (B * B) = (A * B) * (mass d (J ⊓ C) * B) by ring,
        hAB, one_mul]
    _ ≤ _ := hm
    _ = mass d J * mass d C := by
      rw [show ((A * mass d J) * (A * mass d C)) * (B * B) =
        (A * B) * (A * B) * (mass d J * mass d C) by ring, hAB, one_mul, one_mul]

/-- The ratio form of rank-one density; its denominator is proved finite
and nonzero before division is used. -/
theorem mass_inf_le_ratio (m : MonomialOrder (Fin n)) (hd : ∀ i, 0 < d i)
    (J C : Submodule k (MvPolynomial (Fin n) k))
    (hJ : MonomialOrder.WeightedComponentsClosed d J)
    (hC : MonomialOrder.WeightedComponentsClosed d C)
    (hup : IsUpperSet (m.initialExponents J)) (hdown : IsLowerSet (m.initialExponents C)) :
    mass d (J ⊓ C) ≤
      (mass d J / mass d (⊤ : Submodule k (MvPolynomial (Fin n) k))) * mass d C := by
  have h := (ENNReal.le_div_iff_mul_le
    (Or.inl (mass_top_ne_zero d m hd)) (Or.inl (mass_top_ne_top d m hd))).mpr
      (mass_inf_mul_mass_top_le d m hd J C hJ hC hup hdown)
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

end

end WeightedPolynomialDensity
