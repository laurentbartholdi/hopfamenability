/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.FreeAlgebraGrading
import Amenability.FirstLetterRelationKernel
import Amenability.WeightedRelationBound

/-! # Weighted bounds for actual first-letter relation vectors -/

open Module
open scoped ENNReal

namespace FreeAlgebra

noncomputable section

variable {k B : Type*} [Field k] [Ring B] [Algebra k B] {r : ℕ}

theorem firstLetterVector_mem_degree (G : ℕ → Submodule k B)
    (π : FreeAlgebra k (Fin r) →ₐ[k] B)
    (hπ : ∀ n x, x ∈ wordGrading k (Fin r) n → π x ∈ G n)
    {f : FreeAlgebra k (Fin r)} {n : ℕ} (hf : f ∈ wordGrading k (Fin r) (n + 1)) :
    ∀ i, firstLetterVector π f i ∈ G n := by
  intro i
  apply hπ
  exact firstLetter_map_wordGrading i n ⟨f, hf, rfl⟩

variable {L : Type*} [CharZero k] [LieRing L] [LieAlgebra k L] {n : ℕ}

/-- The finite relator reduction and the PBW right-module bound combine for
the actual derivative vectors. The finite subspace is already contained in
the relation module and the coordinate power; neither inclusion is assumed
for the entire kernel of a further quotient. -/
theorem exists_finite_derivative_mass_bound
    (b : Basis (Fin n) k L) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    [GradedAlgebra (UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule b d)]
    (π : FreeAlgebra k (Fin r) →ₐ[k] UniversalEnvelopingAlgebra k L)
    (hπ : ∀ j x, x ∈ wordGrading k (Fin r) j →
      π x ∈ UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule b d j)
    (R : Set (FreeAlgebra k (Fin r))) (e : R → ℕ)
    (hR : ∀ f : R, f.val ∈ wordGrading k (Fin r) (e f + 1))
    (C : Submodule k (UniversalEnvelopingAlgebra k L)) (hC : HopfAmenability.IsSubcoalgebra C)
    (hChom : UniversalEnvelopingAlgebra.PBWComponentsClosed b d C)
    (Z : Submodule k (Fin r → UniversalEnvelopingAlgebra k L)) [FiniteDimensional k Z]
    (hZD : Z ≤ (derivativeRightModule π R).restrictScalars k)
    (hZC : Z ≤ GradedVector.power C r) :
    ∃ s : Finset R,
      GradedVector.mass (UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule b d) Z ≤
        (∑ f ∈ s, (2 : ℝ≥0∞)⁻¹ ^ e f) * UniversalEnvelopingAlgebra.pbwHilbertMass b d C := by
  classical
  obtain ⟨S, hSR, hZS⟩ := exists_finite_derivativeRightModule_for_subspace π R Z hZD
  let s := S.subtype (· ∈ R)
  have hset : (fun f : R => firstLetterVector π f.val) '' (s : Set R) =
      firstLetterVector π '' (S : Set _) := by
    ext x
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f.val, (Finset.mem_subtype.mp hf), rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, hSR hf⟩, Finset.mem_subtype.mpr hf, rfl⟩
  refine ⟨s, UniversalEnvelopingAlgebra.finite_relation_mass_le b d hd
    (fun f : R => firstLetterVector π f.val) e (fun f => firstLetterVector_mem_degree _ π hπ
      (hR f)) s C hC hChom Z ?_⟩
  rw [hset]
  exact le_inf hZS hZC

end

end FreeAlgebra
