/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingSubspace
import Amenability.WeightedDensityCoarea

/-!
# Weighted maximizers in finite subspaces of an infinite graded space

Only the chosen ambient subspace is finite dimensional. No finite Hilbert
mass of the whole surrounding space is assumed or used.
-/

namespace GradedHilbert

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def subspaceAdmissibleFamily (A : Submodule k V) (𝓛 : HopfAmenability.AdmissibleFamily k V) :
    HopfAmenability.AdmissibleFamily k A where
  admissible S := 𝓛.admissible (S.map A.subtype)
  bot_admissible := by simpa only [Submodule.map_bot] using 𝓛.bot_admissible
  sup_admissible hS hT := by
    rw [Submodule.map_sup]
    exact 𝓛.sup_admissible hS hT
  inf_admissible hS hT := by
    rw [Submodule.map_inf _ A.injective_subtype]
    exact 𝓛.inf_admissible hS hT

variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
variable (A : Submodule k V) [FiniteDimensional k A] (hA : A.IsHomogeneous G)
variable (𝓛 : HopfAmenability.AdmissibleFamily k V)
variable (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)

include hhom in
omit [FiniteDimensional k A] in
theorem subspaceAdmissibleFamily_homogeneous :
    letI := subspaceDecomposition G A hA
    ∀ S, (subspaceAdmissibleFamily A 𝓛).admissible S → S.IsHomogeneous (subspaceGrading G A) := by
  let := subspaceDecomposition G A hA
  intro S hS
  exact (subspaceMap_isHomogeneous_iff G A hA S).mp (hhom _ hS)

variable (E : Submodule k V) (hEA : E ≤ A) (hE : E.IsHomogeneous G)

/-- The actual internal maximizer; the homogeneity proof used here is also
reused by its public specification. -/
def boundedDensityInternal (s : ℝ) : Submodule k A := by
  letI := subspaceDecomposition G A hA
  exact weightedDensitySubspace (subspaceGrading G A) (subspaceAdmissibleFamily A 𝓛)
    (subspaceAdmissibleFamily_homogeneous G A hA 𝓛 hhom) (E.comap A.subtype)
      (subspaceComap_isHomogeneous G A hA E hEA hE) s

/-- The chosen finite-ambient maximizer as an actual subspace of `V`. -/
def boundedDensitySubspace (s : ℝ) : Submodule k V :=
  (boundedDensityInternal G A hA 𝓛 hhom E hEA hE s).map A.subtype

theorem boundedDensityInternal_isLargest (s : ℝ) :
    letI := subspaceDecomposition G A hA
    IsLargestWeightedMaximizer (subspaceGrading G A) (subspaceAdmissibleFamily A 𝓛)
      (E.comap A.subtype) s (boundedDensityInternal G A hA 𝓛 hhom E hEA hE s) := by
  let := subspaceDecomposition G A hA
  exact weightedDensitySubspace_isLargestMaximizer (subspaceGrading G A)
    (subspaceAdmissibleFamily A 𝓛) (subspaceAdmissibleFamily_homogeneous G A hA 𝓛 hhom)
      (E.comap A.subtype) (subspaceComap_isHomogeneous G A hA E hEA hE) s

theorem boundedDensitySubspace_admissible (s : ℝ) :
    𝓛.admissible (boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s) :=
  (boundedDensityInternal_isLargest G A hA 𝓛 hhom E hEA hE s).1.1

theorem boundedDensitySubspace_le (s : ℝ) :
    boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s ≤ A := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

theorem boundedDensitySubspace_isHomogeneous (s : ℝ) :
    (boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s).IsHomogeneous G :=
  hhom _ (boundedDensitySubspace_admissible G A hA 𝓛 hhom E hEA hE s)

instance finiteDimensional_boundedDensitySubspace (s : ℝ) :
    FiniteDimensional k (boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s) :=
  Submodule.finiteDimensional_of_le (boundedDensitySubspace_le G A hA 𝓛 hhom E hEA hE s)

variable [∀ n, FiniteDimensional k (G n)]

theorem realMass_subspace_map (S : Submodule k A) :
    letI := subspaceDecomposition G A hA
    S.IsHomogeneous (subspaceGrading G A) →
      realMass G (S.map A.subtype) = realMass (subspaceGrading G A) S := by
  let := subspaceDecomposition G A hA
  intro hS
  exact congrArg ENNReal.toReal (componentMass_subspace_map G A hA S hS)

include hA in
theorem realMass_subspace_comap (D : Submodule k V) [FiniteDimensional k D]
    (hDA : D ≤ A) (hD : D.IsHomogeneous G) :
    realMass (subspaceGrading G A) (D.comap A.subtype) = realMass G D := by
  let := subspaceDecomposition G A hA
  have h := realMass_subspace_map G A hA (D.comap A.subtype)
    (subspaceComap_isHomogeneous G A hA D hDA hD)
  unfold realMass at h ⊢
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr hDA] at h
  exact h.symm

include hEA hE in
theorem subspace_weightedScore (S : Submodule k A) (s : ℝ) :
    letI := subspaceDecomposition G A hA
    S.IsHomogeneous (subspaceGrading G A) →
      weightedScore (subspaceGrading G A) (E.comap A.subtype) s S =
        realMass G (E ⊓ S.map A.subtype) - s * realMass G (S.map A.subtype) := by
  let := subspaceDecomposition G A hA
  intro hS
  have hmS := realMass_subspace_map G A hA S hS
  have hmI := realMass_subspace_map G A hA ((E.comap A.subtype) ⊓ S)
    (homogeneous_inf (subspaceGrading G A) (subspaceComap_isHomogeneous G A hA E hEA hE) hS)
  unfold weightedScore realMass at hmS hmI ⊢
  rw [Submodule.map_inf _ A.injective_subtype, Submodule.map_comap_subtype,
    inf_eq_right.mpr hEA] at hmI
  rw [← hmI, ← hmS]

/-- Largest-maximizer property in the actual ambient space. The candidates
are exactly the admissible subspaces contained in the finite ambient `A`. -/
theorem boundedDensitySubspace_spec (s : ℝ) (D : Submodule k V)
    [FiniteDimensional k D] (hDA : D ≤ A) (hD : 𝓛.admissible D) :
    let C := boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s
    realMass G (E ⊓ D) - s * realMass G D ≤ realMass G (E ⊓ C) - s * realMass G C := by
  let := subspaceDecomposition G A hA
  have hDhom := hhom D hD
  have hDadm : (subspaceAdmissibleFamily A 𝓛).admissible (D.comap A.subtype) := by
    change 𝓛.admissible ((D.comap A.subtype).map A.subtype)
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hDA]
    exact hD
  have h := (boundedDensityInternal_isLargest G A hA 𝓛 hhom E hEA hE s).1.2 _ hDadm
  have hC := boundedDensitySubspace_isHomogeneous G A hA 𝓛 hhom E hEA hE s
  have hCA := boundedDensitySubspace_le G A hA 𝓛 hhom E hEA hE s
  have hDE := homogeneous_inf G hE hDhom
  have hCE := homogeneous_inf G hE hC
  have hCmap : (boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s).comap A.subtype =
      boundedDensityInternal G A hA 𝓛 hhom E hEA hE s := by
    rw [boundedDensitySubspace, Submodule.comap_map_eq_of_injective A.injective_subtype]
  unfold weightedScore at h
  simp only [← Submodule.comap_inf, ← hCmap] at h
  rw [realMass_subspace_comap G A hA (E ⊓ D) (inf_le_left.trans hEA) hDE,
    realMass_subspace_comap G A hA D hDA hDhom,
    realMass_subspace_comap G A hA (E ⊓ _) (inf_le_left.trans hEA) hCE,
    realMass_subspace_comap G A hA _ hCA hC] at h
  exact h

/-- The ambient maximality is largest maximality, not merely maximal score. -/
theorem boundedDensitySubspace_largest (s : ℝ) (D : Submodule k V)
    [FiniteDimensional k D] (hDA : D ≤ A) (hD : 𝓛.admissible D)
    (hscore : let C := boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s
      realMass G (E ⊓ C) - s * realMass G C ≤ realMass G (E ⊓ D) - s * realMass G D) :
    D ≤ boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s := by
  let := subspaceDecomposition G A hA
  have hDadm : (subspaceAdmissibleFamily A 𝓛).admissible (D.comap A.subtype) := by
    change 𝓛.admissible ((D.comap A.subtype).map A.subtype)
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hDA]
    exact hD
  have hDhom := subspaceComap_isHomogeneous G A hA D hDA (hhom D hD)
  have hCmax := boundedDensityInternal_isLargest G A hA 𝓛 hhom E hEA hE s
  have hChom := subspaceAdmissibleFamily_homogeneous G A hA 𝓛 hhom _ hCmax.1.1
  have hcompare :
      weightedScore (subspaceGrading G A) (E.comap A.subtype) s
          (boundedDensityInternal G A hA 𝓛 hhom E hEA hE s) ≤
        weightedScore (subspaceGrading G A) (E.comap A.subtype) s (D.comap A.subtype) := by
    rw [subspace_weightedScore G A hA E hEA hE _ s hChom,
      subspace_weightedScore G A hA E hEA hE _ s hDhom]
    unfold realMass
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hDA]
    exact hscore
  have hDmax : IsWeightedMaximizer (subspaceGrading G A) (subspaceAdmissibleFamily A 𝓛)
      (E.comap A.subtype) s (D.comap A.subtype) :=
    ⟨hDadm, fun I hI => (hCmax.1.2 I hI).trans hcompare⟩
  have hle := Submodule.map_mono (hCmax.2 (D.comap A.subtype) hDmax)
    (f := A.subtype)
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr hDA] at hle
  exact hle

theorem boundedDensitySubspace_semistable (s : ℝ) (J : Submodule k V)
    [FiniteDimensional k J]
    (hJC : J ≤ boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s) (hJ : 𝓛.admissible J) :
    let C := boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s
    s * (realMass G C - realMass G J) ≤
      realMass G (E ⊓ C) - realMass G ((E ⊓ C) ⊓ J) := by
  have h := boundedDensitySubspace_spec G A hA 𝓛 hhom E hEA hE s J
    (hJC.trans (boundedDensitySubspace_le G A hA 𝓛 hhom E hEA hE s)) hJ
  have heq : (E ⊓ boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s) ⊓ J = E ⊓ J := by
    rw [inf_assoc, inf_eq_right.mpr hJC]
  dsimp only at h ⊢
  unfold realMass at h ⊢
  rw [heq]
  nlinarith

/-- Coarea comparison in two finite ambient subspaces of the same, possibly
infinite-dimensional, graded space. -/
theorem bounded_density_mass_comparison [FiniteDimensional k E] (hAadm : 𝓛.admissible A)
    (B : Submodule k V) [FiniteDimensional k B] (hB : B.IsHomogeneous G)
    (𝓜 : HopfAmenability.AdmissibleFamily k V)
    (hhom' : ∀ D, 𝓜.admissible D → D.IsHomogeneous G) (hBadm : 𝓜.admissible B)
    (F : Submodule k V) [FiniteDimensional k F] (hFB : F ≤ B) (hF : F.IsHomogeneous G)
    (κ : ℝ)
    (hpoint : ∀ s, 0 < s → s < 1 →
      κ * realMass G (boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s) ≤
        realMass G (boundedDensitySubspace G B hB 𝓜 hhom' F hFB hF s)) :
    κ * realMass G E ≤ realMass G F := by
  let := subspaceDecomposition G A hA
  let := subspaceDecomposition G B hB
  have hAint : (subspaceAdmissibleFamily A 𝓛).admissible ⊤ := by
    simpa only [subspaceAdmissibleFamily, Submodule.map_top, Submodule.range_subtype] using hAadm
  have hBint : (subspaceAdmissibleFamily B 𝓜).admissible ⊤ := by
    simpa only [subspaceAdmissibleFamily, Submodule.map_top, Submodule.range_subtype] using hBadm
  have hi := weighted_mass_comparison_of_density (subspaceGrading G A)
    (subspaceAdmissibleFamily A 𝓛) (subspaceAdmissibleFamily_homogeneous G A hA 𝓛 hhom)
      (E.comap A.subtype) (subspaceComap_isHomogeneous G A hA E hEA hE)
    (subspaceGrading G B) (subspaceAdmissibleFamily B 𝓜)
      (subspaceAdmissibleFamily_homogeneous G B hB 𝓜 hhom')
      (F.comap B.subtype) (subspaceComap_isHomogeneous G B hB F hFB hF)
      ⟨⊤, hAint, le_top⟩ ⟨⊤, hBint, le_top⟩ κ (fun s hs0 hs1 => ?_)
  · rw [realMass_subspace_comap G A hA E hEA hE, realMass_subspace_comap G B hB F hFB hF] at hi
    exact hi
  · change κ * realMass (subspaceGrading G A) (boundedDensityInternal G A hA 𝓛 hhom E hEA hE s) ≤
      realMass (subspaceGrading G B) (boundedDensityInternal G B hB 𝓜 hhom' F hFB hF s)
    have hS := subspaceAdmissibleFamily_homogeneous G A hA 𝓛 hhom _
      (boundedDensityInternal_isLargest G A hA 𝓛 hhom E hEA hE s).1.1
    have hT := subspaceAdmissibleFamily_homogeneous G B hB 𝓜 hhom' _
      (boundedDensityInternal_isLargest G B hB 𝓜 hhom' F hFB hF s).1.1
    rw [← realMass_subspace_map G A hA _ hS, ← realMass_subspace_map G B hB _ hT]
    exact hpoint s hs0 hs1

end

end GradedHilbert
