/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.WeightedDensity
import Amenability.FiniteAffineCoarea

/-! # Finite coarea for the actual weighted density maximizers -/

namespace GradedHilbert

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
variable (𝓛 : HopfAmenability.AdmissibleFamily k V)

theorem finite_weightedProfiles (E : Submodule k V) :
    Set.Finite {p : ℝ × ℝ | ∃ C, 𝓛.admissible C ∧
      (realMass G (E ⊓ C), realMass G C) = p} := by
  let Q := {q : ℝ | ∃ (S : Submodule k V) (_ : FiniteDimensional k S),
    S ≤ (⊤ : Submodule k V) ∧ realMass G S = q}
  have hQ : Q.Finite := finite_realMass_values G ⊤
  apply (hQ.prod hQ).subset
  rintro p ⟨C, _, rfl⟩
  exact ⟨⟨E ⊓ C, inferInstance, le_top, rfl⟩, ⟨C, inferInstance, le_top, rfl⟩⟩

/-- Only profiles realized by actual admissible subspaces are included. -/
def weightedProfiles (E : Submodule k V) : Finset (ℝ × ℝ) :=
  (finite_weightedProfiles G 𝓛 E).toFinset

theorem weightedProfile_mem (E C : Submodule k V) (hC : 𝓛.admissible C) :
    (realMass G (E ⊓ C), realMass G C) ∈ weightedProfiles G 𝓛 E := by
  exact (finite_weightedProfiles G 𝓛 E).mem_toFinset.mpr ⟨C, hC, rfl⟩

variable (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
variable (E : Submodule k V) (hE : E.IsHomogeneous G)

def densityProfile (s : ℝ) : ℝ × ℝ :=
  (realMass G (E ⊓ weightedDensitySubspace G 𝓛 hhom E hE s),
    realMass G (weightedDensitySubspace G 𝓛 hhom E hE s))

theorem densityProfile_mem (s : ℝ) : densityProfile G 𝓛 hhom E hE s ∈ weightedProfiles G 𝓛 E :=
  weightedProfile_mem G 𝓛 E _ (weightedDensitySubspace_isLargestMaximizer G 𝓛 hhom E hE s).1.1

theorem densityProfile_max (s : ℝ) (p : ℝ × ℝ) (hp : p ∈ weightedProfiles G 𝓛 E) :
    FiniteAffineCoarea.score p s ≤ FiniteAffineCoarea.score (densityProfile G 𝓛 hhom E hE s) s := by
  obtain ⟨C, hC, rfl⟩ := (finite_weightedProfiles G 𝓛 E).mem_toFinset.mp hp
  exact (weightedDensitySubspace_isLargestMaximizer G 𝓛 hhom E hE s).1.2 C hC

theorem densityProfile_score_zero
    (hA : ∃ A : Submodule k V, 𝓛.admissible A ∧ E ≤ A) :
    FiniteAffineCoarea.score (densityProfile G 𝓛 hhom E hE 0) 0 = realMass G E := by
  obtain ⟨A, hAadm, hEA⟩ := hA
  have hlo := densityProfile_max G 𝓛 hhom E hE 0 _ (weightedProfile_mem G 𝓛 E A hAadm)
  have hhi : realMass G (E ⊓ weightedDensitySubspace G 𝓛 hhom E hE 0) ≤ realMass G E :=
    realMass_mono G inf_le_left
  have heq : E ⊓ A = E := inf_eq_left.mpr hEA
  simp only [FiniteAffineCoarea.score, densityProfile, realMass, zero_mul, sub_zero] at hlo hhi ⊢
  rw [heq] at hlo
  exact le_antisymm hhi hlo

theorem densityProfile_score_one :
    FiniteAffineCoarea.score (densityProfile G 𝓛 hhom E hE 1) 1 = 0 := by
  have hlo := densityProfile_max G 𝓛 hhom E hE 1 _
    (weightedProfile_mem G 𝓛 E ⊥ 𝓛.bot_admissible)
  have hhi : realMass G (E ⊓ weightedDensitySubspace G 𝓛 hhom E hE 1) ≤
      realMass G (weightedDensitySubspace G 𝓛 hhom E hE 1) := realMass_mono G inf_le_right
  simp only [FiniteAffineCoarea.score, densityProfile, inf_bot_eq, realMass_bot,
    one_mul, sub_self] at hlo
  unfold FiniteAffineCoarea.score densityProfile
  simp only [one_mul]
  linarith

/-- Exact coarea on any finite partition containing all profile crossings.
The selected subspaces are evaluated at chamber midpoints. -/
theorem weighted_coarea_on_partition
    (hA : ∃ A : Submodule k V, 𝓛.admissible A ∧ E ≤ A)
    (N : ℕ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (htN : t N = 1)
    (hstep : ∀ i < N, t i < t (i + 1))
    (hnocross : ∀ i < N, ∀ p ∈ weightedProfiles G 𝓛 E, ∀ q ∈ weightedProfiles G 𝓛 E,
      p.2 ≠ q.2 → ¬ (t i < FiniteAffineCoarea.crossing p q ∧
        FiniteAffineCoarea.crossing p q < t (i + 1))) :
    ∑ i ∈ Finset.range N, (t (i + 1) - t i) *
      realMass G (weightedDensitySubspace G 𝓛 hhom E hE ((t i + t (i + 1)) / 2)) =
      realMass G E := by
  have h := FiniteAffineCoarea.coarea_on_partition (weightedProfiles G 𝓛 E)
    (densityProfile G 𝓛 hhom E hE) (densityProfile_mem G 𝓛 hhom E hE)
      (densityProfile_max G 𝓛 hhom E hE) N t hstep hnocross
  rw [ht0, htN, densityProfile_score_zero G 𝓛 hhom E hE hA,
    densityProfile_score_one G 𝓛 hhom E hE, sub_zero] at h
  exact h

/-- The crossing-free partition is constructed from the finite set of
actual profiles. Thus the coarea identity has no assumed partition. -/
theorem exists_weighted_coarea
    (hA : ∃ A : Submodule k V, 𝓛.admissible A ∧ E ≤ A) :
    ∃ (N : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t N = 1 ∧
      (∀ i < N, t i < t (i + 1)) ∧
      ∑ i ∈ Finset.range N, (t (i + 1) - t i) *
        realMass G (weightedDensitySubspace G 𝓛 hhom E hE ((t i + t (i + 1)) / 2)) =
        realMass G E := by
  obtain ⟨N, t, ht0, htN, hstep, hno⟩ :=
    FiniteAffineCoarea.exists_partition (weightedProfiles G 𝓛 E)
  exact ⟨N, t, ht0, htN, hstep, weighted_coarea_on_partition G 𝓛 hhom E hE hA
    N t ht0 htN hstep hno⟩

section Comparison

variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
variable (H : ℕ → Submodule k W) [DirectSum.Decomposition H]
variable (𝓜 : HopfAmenability.AdmissibleFamily k W)
variable (hhom' : ∀ D, 𝓜.admissible D → D.IsHomogeneous H)
variable (F : Submodule k W) (hF : F.IsHomogeneous H)

/-- Pointwise comparison of the actual density maximizers transfers to
their source masses, using a constructed common finite partition. -/
theorem weighted_mass_comparison_of_density
    (hA : ∃ A : Submodule k V, 𝓛.admissible A ∧ E ≤ A)
    (hB : ∃ B : Submodule k W, 𝓜.admissible B ∧ F ≤ B) (κ : ℝ)
    (hpoint : ∀ s, 0 < s → s < 1 →
      κ * realMass G (weightedDensitySubspace G 𝓛 hhom E hE s) ≤
        realMass H (weightedDensitySubspace H 𝓜 hhom' F hF s)) :
    κ * realMass G E ≤ realMass H F := by
  classical
  let P := weightedProfiles G 𝓛 E
  let Q := weightedProfiles H 𝓜 F
  obtain ⟨N, t, ht0, htN, hstep, hno⟩ := FiniteAffineCoarea.exists_partition (P ∪ Q)
  have hnoP : ∀ i < N, ∀ p ∈ P, ∀ q ∈ P, p.2 ≠ q.2 →
      ¬ (t i < FiniteAffineCoarea.crossing p q ∧
        FiniteAffineCoarea.crossing p q < t (i + 1)) :=
    fun i hi p hp q hq => hno i hi p (Finset.mem_union_left Q hp) q (Finset.mem_union_left Q hq)
  have hnoQ : ∀ i < N, ∀ p ∈ Q, ∀ q ∈ Q, p.2 ≠ q.2 →
      ¬ (t i < FiniteAffineCoarea.crossing p q ∧
        FiniteAffineCoarea.crossing p q < t (i + 1)) :=
    fun i hi p hp q hq => hno i hi p (Finset.mem_union_right P hp) q (Finset.mem_union_right P hq)
  have hmE := weighted_coarea_on_partition G 𝓛 hhom E hE hA N t ht0 htN hstep hnoP
  have hmF := weighted_coarea_on_partition H 𝓜 hhom' F hF hB N t ht0 htN hstep hnoQ
  calc
    κ * realMass G E = ∑ i ∈ Finset.range N, (t (i + 1) - t i) *
        (κ * realMass G (weightedDensitySubspace G 𝓛 hhom E hE ((t i + t (i + 1)) / 2))) := by
      rw [← hmE, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i ∈ Finset.range N, (t (i + 1) - t i) *
        realMass H (weightedDensitySubspace H 𝓜 hhom' F hF ((t i + t (i + 1)) / 2)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN := Finset.mem_range.mp hi
      have hlo := (FiniteAffineCoarea.partition_bounds N t ht0 htN hstep hiN.le).1
      have hhi := (FiniteAffineCoarea.partition_bounds N t ht0 htN hstep
        (Nat.succ_le_of_lt hiN)).2
      have hlt := hstep i hiN
      exact mul_le_mul_of_nonneg_left
        (hpoint _ (by linarith) (by linarith)) (sub_nonneg.mpr hlt.le)
    _ = _ := hmF

end Comparison

end

end GradedHilbert
