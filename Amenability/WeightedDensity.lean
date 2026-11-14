/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertFiniteProfiles
import Amenability.DensityLattice

/-!
# Largest maximizers for weighted density

Finite degree profiles replace the ordinary dimension pairs used by the
unweighted density filtration. This file preserves that existing API.
-/

namespace GradedHilbert

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

theorem homogeneous_inf {S T : Submodule k V}
    (hS : S.IsHomogeneous G) (hT : T.IsHomogeneous G) : (S ⊓ T).IsHomogeneous G :=
  fun n _ hx => ⟨hS n hx.1, hT n hx.2⟩

theorem homogeneous_sup {S T : Submodule k V}
    (hS : S.IsHomogeneous G) (hT : T.IsHomogeneous G) : (S ⊔ T).IsHomogeneous G := by
  intro n x hx
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
  simpa only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add] using
    (S ⊔ T).add_mem (Submodule.mem_sup_left (hS n hs)) (Submodule.mem_sup_right (hT n ht))

variable [FiniteDimensional k V]

/-- The actual weighted density score on a finite-dimensional graded space. -/
def weightedScore (E : Submodule k V) (s : ℝ) (C : Submodule k V) : ℝ :=
  realMass G (E ⊓ C) - s * realMass G C

theorem finite_range_weightedScore (E : Submodule k V) (s : ℝ) :
    (Set.range (weightedScore G E s)).Finite := by
  let Q := {q : ℝ | ∃ (S : Submodule k V) (_ : FiniteDimensional k S),
    S ≤ (⊤ : Submodule k V) ∧ realMass G S = q}
  have hQ : Q.Finite := finite_realMass_values G ⊤
  apply ((hQ.prod hQ).image (fun p : ℝ × ℝ => p.1 - s * p.2)).subset
  rintro q ⟨C, rfl⟩
  refine ⟨(realMass G (E ⊓ C), realMass G C), ?_, rfl⟩
  exact ⟨⟨E ⊓ C, inferInstance, le_top, rfl⟩, ⟨C, inferInstance, le_top, rfl⟩⟩

theorem intersection_realMass_supermodular {E C D : Submodule k V}
    (hE : E.IsHomogeneous G) (hC : C.IsHomogeneous G) (hD : D.IsHomogeneous G) :
    realMass G (E ⊓ C) + realMass G (E ⊓ D) ≤
      realMass G (E ⊓ (C ⊔ D)) + realMass G (E ⊓ (C ⊓ D)) := by
  have hmod := realMass_sup_add_inf G (homogeneous_inf G hE hC) (homogeneous_inf G hE hD)
  have hle : (E ⊓ C) ⊔ (E ⊓ D) ≤ E ⊓ (C ⊔ D) :=
    sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
      (le_inf inf_le_left (inf_le_right.trans le_sup_right))
  have hm := realMass_mono G hle
  have hi : (E ⊓ C) ⊓ (E ⊓ D) = E ⊓ (C ⊓ D) := by
    ext x
    simp only [Submodule.mem_inf]
    tauto
  unfold realMass at hmod hm ⊢
  rw [hi] at hmod
  linarith

theorem weightedScore_supermodular {E C D : Submodule k V} (s : ℝ)
    (hE : E.IsHomogeneous G) (hC : C.IsHomogeneous G) (hD : D.IsHomogeneous G) :
    weightedScore G E s C + weightedScore G E s D ≤
      weightedScore G E s (C ⊔ D) + weightedScore G E s (C ⊓ D) := by
  have hi := intersection_realMass_supermodular G hE hC hD
  have hm := realMass_sup_add_inf G hC hD
  have hms := congrArg (fun q : ℝ => s * q) hm
  unfold weightedScore
  nlinarith [hms]

variable (𝓛 : HopfAmenability.AdmissibleFamily k V)

def IsWeightedMaximizer (E : Submodule k V) (s : ℝ) (C : Submodule k V) : Prop :=
  𝓛.admissible C ∧ ∀ D, 𝓛.admissible D → weightedScore G E s D ≤ weightedScore G E s C

def IsLargestWeightedMaximizer (E : Submodule k V) (s : ℝ) (C : Submodule k V) : Prop :=
  IsWeightedMaximizer G 𝓛 E s C ∧ ∀ D, IsWeightedMaximizer G 𝓛 E s D → D ≤ C

theorem exists_weightedMaximizer (E : Submodule k V) (s : ℝ) :
    ∃ C, IsWeightedMaximizer G 𝓛 E s C := by
  let Q := {q : ℝ | ∃ C, 𝓛.admissible C ∧ weightedScore G E s C = q}
  have hQ : Q.Finite := (finite_range_weightedScore G E s).subset (by
    rintro q ⟨C, _, rfl⟩; exact ⟨C, rfl⟩)
  have hn : Q.Nonempty := ⟨weightedScore G E s ⊥, ⊥, 𝓛.bot_admissible, rfl⟩
  obtain ⟨q, ⟨C, hC, hCq⟩, hq⟩ := Set.exists_max_image Q id hQ hn
  refine ⟨C, hC, ?_⟩
  intro D hD
  simpa only [id_eq, ← hCq] using hq (weightedScore G E s D) ⟨D, hD, rfl⟩

theorem IsWeightedMaximizer.sup
    (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
    {E C D : Submodule k V} {s : ℝ} (hE : E.IsHomogeneous G)
    (hC : IsWeightedMaximizer G 𝓛 E s C) (hD : IsWeightedMaximizer G 𝓛 E s D) :
    IsWeightedMaximizer G 𝓛 E s (C ⊔ D) := by
  have hsup := 𝓛.sup_admissible hC.1 hD.1
  have hinf := 𝓛.inf_admissible hC.1 hD.1
  have hsuper := weightedScore_supermodular G s hE (hhom C hC.1) (hhom D hD.1)
  have hscore : weightedScore G E s C ≤ weightedScore G E s (C ⊔ D) := by
    have hCD := hD.2 C hC.1
    have hI := hC.2 (C ⊓ D) hinf
    linarith
  exact ⟨hsup, fun A hA => (hC.2 A hA).trans hscore⟩

/-- Finite profiles give a maximum. Among maximizers, largest ordinary
dimension and sum closure give the unique largest subspace. -/
theorem exists_largestWeightedMaximizer
    (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
    (E : Submodule k V) (hE : E.IsHomogeneous G) (s : ℝ) :
    ∃ C, IsLargestWeightedMaximizer G 𝓛 E s C := by
  let Q := {d : ℕ | ∃ C, IsWeightedMaximizer G 𝓛 E s C ∧ Module.finrank k C = d}
  have hQ : Q.Finite := (Set.finite_Iic (Module.finrank k V)).subset (by
    rintro d ⟨C, _, rfl⟩; exact Submodule.finrank_le C)
  obtain ⟨C₀, hC₀⟩ := exists_weightedMaximizer G 𝓛 E s
  have hn : Q.Nonempty := ⟨Module.finrank k C₀, C₀, hC₀, rfl⟩
  obtain ⟨d, ⟨C, hC, hCd⟩, hd⟩ := Set.exists_max_image Q id hQ hn
  refine ⟨C, hC, ?_⟩
  intro D hD
  have hsup := IsWeightedMaximizer.sup G 𝓛 hhom hE hC hD
  have hdim : Module.finrank k (C ⊔ D : Submodule k V) ≤ Module.finrank k C := by
    simpa only [id_eq, ← hCd] using
      hd (Module.finrank k (C ⊔ D : Submodule k V)) ⟨C ⊔ D, hsup, rfl⟩
  have heq : C = C ⊔ D := Submodule.eq_of_le_of_finrank_le le_sup_left hdim
  exact heq.symm ▸ le_sup_right

omit [DirectSum.Decomposition G] in
theorem IsLargestWeightedMaximizer.unique
    {E C D : Submodule k V} {s : ℝ}
    (hC : IsLargestWeightedMaximizer G 𝓛 E s C)
    (hD : IsLargestWeightedMaximizer G 𝓛 E s D) : C = D :=
  le_antisymm (hD.2 C hC.1) (hC.2 D hD.1)

omit [DirectSum.Decomposition G] in
/-- Comparing a maximizer with a subcoalgebra inside it is exactly the
weighted semistability inequality used by primitive transfer. -/
theorem IsWeightedMaximizer.semistable
    {E C J : Submodule k V} {s : ℝ}
    (hC : IsWeightedMaximizer G 𝓛 E s C) (hJ : 𝓛.admissible J) (hJC : J ≤ C) :
    s * (realMass G C - realMass G J) ≤
      realMass G (E ⊓ C) - realMass G ((E ⊓ C) ⊓ J) := by
  have hscore := hC.2 J hJ
  have heq : (E ⊓ C) ⊓ J = E ⊓ J := by
    rw [inf_assoc, inf_eq_right.mpr hJC]
  unfold weightedScore realMass at hscore
  unfold realMass
  rw [heq]
  nlinarith

/-- Increasing the parameter decreases the maximizing subspace. Strict
positivity of Hilbert mass on homogeneous quotients supplies the order step. -/
theorem largestWeightedMaximizer_antitone
    (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
    {E Cs Ct : Submodule k V} {s t : ℝ} (hE : E.IsHomogeneous G) (hst : s < t)
    (hs : IsLargestWeightedMaximizer G 𝓛 E s Cs)
    (ht : IsLargestWeightedMaximizer G 𝓛 E t Ct) : Ct ≤ Cs := by
  have hS := 𝓛.sup_admissible hs.1.1 ht.1.1
  have hI := 𝓛.inf_admissible hs.1.1 ht.1.1
  have hsS := hs.1.2 (Cs ⊔ Ct) hS
  have htI := ht.1.2 (Cs ⊓ Ct) hI
  have hr := intersection_realMass_supermodular G hE (hhom Cs hs.1.1) (hhom Ct ht.1.1)
  have hm := realMass_sup_add_inf G (hhom Cs hs.1.1) (hhom Ct ht.1.1)
  have hms := congrArg (fun q : ℝ => s * q) hm
  have hle : realMass G (Cs ⊓ Ct) ≤ realMass G Ct := realMass_mono G inf_le_right
  have heq : realMass G (Cs ⊓ Ct) = realMass G Ct := by
    apply le_antisymm hle
    by_contra hn
    have hpos : 0 < (t - s) * (realMass G Ct - realMass G (Cs ⊓ Ct)) :=
      mul_pos (sub_pos.mpr hst) (sub_pos.mpr (lt_of_not_ge hn))
    unfold weightedScore at hsS htI
    nlinarith [hms]
  have hIeq : Cs ⊓ Ct = Ct :=
    eq_of_le_of_realMass_eq G (hhom _ hI) (hhom _ ht.1.1) inf_le_right heq
  exact hIeq ▸ inf_le_left

/-- A choice of the uniquely determined largest weighted maximizer. -/
def weightedDensitySubspace (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
    (E : Submodule k V) (hE : E.IsHomogeneous G) (s : ℝ) : Submodule k V :=
  Classical.choose (exists_largestWeightedMaximizer G 𝓛 hhom E hE s)

theorem weightedDensitySubspace_isLargestMaximizer
    (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
    (E : Submodule k V) (hE : E.IsHomogeneous G) (s : ℝ) :
    IsLargestWeightedMaximizer G 𝓛 E s (weightedDensitySubspace G 𝓛 hhom E hE s) :=
  Classical.choose_spec (exists_largestWeightedMaximizer G 𝓛 hhom E hE s)

theorem weightedDensitySubspace_antitone
    (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
    (E : Submodule k V) (hE : E.IsHomogeneous G) :
    Antitone (weightedDensitySubspace G 𝓛 hhom E hE) := by
  intro s t hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact largestWeightedMaximizer_antitone G 𝓛 hhom hE hlt
      (weightedDensitySubspace_isLargestMaximizer G 𝓛 hhom E hE s)
      (weightedDensitySubspace_isLargestMaximizer G 𝓛 hhom E hE t)

theorem IsWeightedMaximizer.eq_bot_of_one_lt
    (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
    {E C : Submodule k V} {s : ℝ} (hs : 1 < s)
    (hC : IsWeightedMaximizer G 𝓛 E s C) : C = ⊥ := by
  by_contra hne
  have hbot : (⊥ : Submodule k V).IsHomogeneous G := by
    intro n x hx
    have hx0 : x = 0 := hx
    simp only [hx0, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero,
      Submodule.zero_mem]
  have hpos := realMass_strictMono G hbot (hhom C hC.1) (bot_lt_iff_ne_bot.mpr hne)
  rw [realMass_bot] at hpos
  have hle : realMass G (E ⊓ C) ≤ realMass G C := realMass_mono G inf_le_right
  have hscore := hC.2 ⊥ 𝓛.bot_admissible
  simp only [weightedScore, inf_bot_eq, realMass_bot, mul_zero, sub_self] at hscore
  nlinarith

end

end GradedHilbert
