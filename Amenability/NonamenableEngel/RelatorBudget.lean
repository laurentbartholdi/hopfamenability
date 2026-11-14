/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Choice of Engel exponents

Stage `n` in this file is stage `n+1` in the paper. The integer inequality
is the paper's relation-budget inequality with denominators cleared.
-/

namespace HopfAmenability.NonamenableEngel

open Filter Topology

/-- Denominator-free version of the stage-`n+1` budget, with `m ≥ 2`. -/
def ExponentBudget (n m : ℕ) : Prop :=
  2 ≤ m ∧ 4 * (m + n).choose n * 2 ^ (n + 2) ≤ 2 ^ m

instance (n m : ℕ) : Decidable (ExponentBudget n m) := inferInstanceAs
  (Decidable (2 ≤ m ∧ 4 * (m + n).choose n * 2 ^ (n + 2) ≤ 2 ^ m))

/-- A fixed polynomial is eventually smaller than an exponential, so the
budget admits an exponent at every stage. -/
theorem exists_exponentBudget (n : ℕ) : ∃ m, ExponentBudget n m := by
  have ht : Tendsto
      (fun m : ℕ => (4 : ℝ) * (m + 1 : ℕ) ^ n * 2 ^ (n + 2) / 2 ^ m)
      atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_div_const_pow_of_one_lt n
      (show (1 : ℝ) < 2 by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const
        ((8 : ℝ) * 2 ^ (n + 2))
    convert h using 1
    · ext m
      simp only [Function.comp_apply, pow_succ]
      field_simp
      ring
    · simp
  have hevent : ∀ᶠ m : ℕ in atTop,
      (4 : ℝ) * (m + 1 : ℕ) ^ n * 2 ^ (n + 2) / 2 ^ m < 1 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨m, hm2, hm⟩ := (eventually_ge_atTop 2 |>.and hevent).exists
  refine ⟨m, hm2, ?_⟩
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  have hbound := (div_lt_one hpow).mp hm
  have hchoose : ((m + n).choose n : ℝ) ≤ (m + 1 : ℕ) ^ n := by
    exact_mod_cast Nat.choose_add_le_add_one_pow m n
  have hreal : (4 : ℝ) * (m + n).choose n * 2 ^ (n + 2) ≤ 2 ^ m := by
    calc
      _ ≤ (4 : ℝ) * (m + 1 : ℕ) ^ n * 2 ^ (n + 2) := by gcongr
      _ ≤ _ := hbound.le
  exact_mod_cast hreal

/-- The least exponent reproduces the choice in the manuscript. -/
noncomputable def engelExponent (n : ℕ) : ℕ := Nat.find (exists_exponentBudget n)

theorem engelExponent_spec (n : ℕ) : ExponentBudget n (engelExponent n) :=
  Nat.find_spec (exists_exponentBudget n)

theorem engelExponent_min (n m : ℕ) (hm : ExponentBudget n m) : engelExponent n ≤ m :=
  Nat.find_min' (exists_exponentBudget n) hm

theorem engelExponent_zero : engelExponent 0 = 4 := by
  apply le_antisymm (engelExponent_min 0 4 (by decide))
  have h := engelExponent_spec 0
  by_contra! hlt
  have hsmall : engelExponent 0 < 4 := by omega
  interval_cases hval : engelExponent 0 <;> norm_num [ExponentBudget, Nat.choose] at h

theorem engelExponent_one : engelExponent 1 = 9 := by
  apply le_antisymm (engelExponent_min 1 9 (by decide))
  have h := engelExponent_spec 1
  by_contra! hlt
  have hsmall : engelExponent 1 < 9 := by omega
  interval_cases hval : engelExponent 1 <;> norm_num [ExponentBudget, Nat.choose] at h

theorem engelExponent_two : engelExponent 2 = 13 := by
  apply le_antisymm (engelExponent_min 2 13 (by decide))
  have h := engelExponent_spec 2
  by_contra! hlt
  have hsmall : engelExponent 2 < 13 := by omega
  interval_cases hval : engelExponent 2 <;> norm_num [ExponentBudget, Nat.choose] at h

/-- Parameter monomials of total parameter degree `m_n`. -/
abbrev StageMultiindex (n : ℕ) :=
  {a : Fin (n + 1) → ℕ // ∑ i, a i = engelExponent n}

noncomputable instance (n : ℕ) : Fintype (StageMultiindex n) :=
  Fintype.ofEquiv (Sym (Fin (n + 1)) (engelExponent n))
    (Sym.equivNatSumOfFintype _ _)

/-- Stars and bars, for the actual parameter-monomial label type. -/
theorem card_stageMultiindex (n : ℕ) :
    Fintype.card (StageMultiindex n) = (engelExponent n + n).choose n := by
  rw [← Fintype.card_congr (Sym.equivNatSumOfFintype (Fin (n + 1)) (engelExponent n)),
    Sym.card_sym_eq_choose, Fintype.card_fin]
  have heq : n + 1 + engelExponent n - 1 = engelExponent n + n := by omega
  rw [heq, Nat.choose_symm_add]

/-- One coefficient label for each of the four generator identities and
each parameter monomial. Zero coefficients and duplicates may be retained. -/
abbrev StageLabel (n : ℕ) := Fin 4 × StageMultiindex n

abbrev RelatorLabel := Σ n, StageLabel n

theorem card_stageLabel (n : ℕ) :
    Fintype.card (StageLabel n) = 4 * (engelExponent n + n).choose n := by
  simp [StageLabel, Fintype.card_prod, card_stageMultiindex]

/-- The stage inequality in the paper's real-weight notation. -/
theorem stage_label_weight_bound (n : ℕ) :
    (Fintype.card (StageLabel n) : ℝ) * (1 / 2 : ℝ) ^ engelExponent n ≤
      (1 / 2 : ℝ) ^ (n + 2) := by
  rw [card_stageLabel]
  simp only [one_div_pow, mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [mul_one, one_mul, Nat.cast_mul, Nat.cast_ofNat] using
    (show (4 : ℝ) * (engelExponent n + n).choose n * 2 ^ (n + 2) ≤
      2 ^ engelExponent n by exact_mod_cast (engelExponent_spec n).2)

/-- The finite-subset route to the relator budget. The only hypothesis on
the supplied degree labels is the proved lower bound required of coefficient
relations; this lemma does not assert that any Lie relators have been constructed. -/
theorem finite_degree_budget (d : RelatorLabel → ℕ)
    (hd : ∀ r, 1 + engelExponent r.1 ≤ d r) (s : Finset RelatorLabel) :
    ∑ r ∈ s, (1 / 2 : ℝ) ^ (d r - 1) ≤ 1 / 2 := by
  classical
  let t := s.image Sigma.fst
  have hstage (n : ℕ) :
      ∑ r : StageLabel n, (1 / 2 : ℝ) ^ (d ⟨n, r⟩ - 1) ≤ (1 / 2 : ℝ) ^ (n + 2) := by
    calc
      _ ≤ ∑ _ : StageLabel n, (1 / 2 : ℝ) ^ engelExponent n := by
        apply Finset.sum_le_sum
        intro r _
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        have h : 1 + engelExponent n ≤ d ⟨n, r⟩ := hd ⟨n, r⟩
        omega
      _ = (Fintype.card (StageLabel n) : ℝ) * (1 / 2 : ℝ) ^ engelExponent n := by simp
      _ ≤ _ := stage_label_weight_bound n
  have hs : s ⊆ t.sigma (fun _ => Finset.univ) := by
    intro r hr
    exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hr, Finset.mem_univ _⟩
  calc
    _ ≤ ∑ r ∈ t.sigma (fun _ => Finset.univ), (1 / 2 : ℝ) ^ (d r - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = ∑ n ∈ t, ∑ r : StageLabel n, (1 / 2 : ℝ) ^ (d ⟨n, r⟩ - 1) :=
      Finset.sum_sigma _ _ _
    _ ≤ ∑ n ∈ t, (1 / 2 : ℝ) ^ (n + 2) := Finset.sum_le_sum (fun n _ => hstage n)
    _ = (1 / 2 : ℝ) ^ 2 * ∑ n ∈ t, (1 / 2 : ℝ) ^ n := by
      simp only [pow_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ ≤ (1 / 2 : ℝ) ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
      gcongr
      exact summable_geometric_two.sum_le_tsum t (fun _ _ => by positivity)
    _ = 1 / 2 := by rw [tsum_geometric_two]; norm_num

end HopfAmenability.NonamenableEngel
