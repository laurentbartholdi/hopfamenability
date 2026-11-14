/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.PresentedEnvelopingGrading
import Amenability.EnvelopingEquivalence

/-! # Intrinsic ordinary UEA gradings from genuine graded free presentations

The homogeneous elements of the kernel generate the kernel whenever it is
homogeneous. The resulting quotient Lie equivalence and ordinary UEA
equivalence transport the proved presentation grading to the actual target.
-/

namespace FreeLieAlgebra

noncomputable section

variable {k X L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

def homogeneousKernelGenerators (f : FreeLieAlgebra k X →ₗ⁅k⁆ L) : Set (FreeLieAlgebra k X) :=
  {x | x ∈ f.ker ∧ ∃ n, x ∈ wordGrading k X n}

theorem homogeneousKernelIdeal_eq (f : FreeLieAlgebra k X →ₗ⁅k⁆ L)
    (hker : f.ker.toSubmodule.IsHomogeneous (wordGrading k X)) :
    relatorIdeal (homogeneousKernelGenerators f) = f.ker := by
  apply le_antisymm
  · apply LieSubmodule.lieSpan_le.mpr
    intro x hx
    exact hx.1
  · change f.ker.toSubmodule ≤
      (relatorIdeal (homogeneousKernelGenerators f)).toSubmodule
    rw [← GradedHilbert.homogeneousCore_eq (wordGrading k X) f.ker.toSubmodule hker]
    exact LieSubmodule.submodule_span_le_lieSpan

def quotientPresentationEquiv (f : FreeLieAlgebra k X →ₗ⁅k⁆ L) (hf : Function.Surjective f)
    (hker : f.ker.toSubmodule.IsHomogeneous (wordGrading k X)) :
    (FreeLieAlgebra k X ⧸ relatorIdeal (homogeneousKernelGenerators f)) ≃ₗ⁅k⁆ L :=
  (HopfAmenability.LieIdeal.quotientCongr (homogeneousKernelIdeal_eq f hker)).trans
    (f.quotKerEquivOfSurjective hf)

@[simp]
theorem quotientPresentationEquiv_mk (f : FreeLieAlgebra k X →ₗ⁅k⁆ L)
    (hf : Function.Surjective f) (hker : f.ker.toSubmodule.IsHomogeneous (wordGrading k X))
    (x : FreeLieAlgebra k X) :
    quotientPresentationEquiv f hf hker
      (HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal (homogeneousKernelGenerators f)) x) =
        f x := by
  simp only [quotientPresentationEquiv, LieEquiv.trans_apply,
    HopfAmenability.LieIdeal.quotientCongr_mk, LieHom.quotKerEquivOfSurjective_mk]

def generatedEnvelopingGrading (f : FreeLieAlgebra k X →ₗ⁅k⁆ L)
    (hf : Function.Surjective f) (hker : f.ker.toSubmodule.IsHomogeneous (wordGrading k X))
    (n : ℕ) : Submodule k (UniversalEnvelopingAlgebra k L) :=
  (envelopingWordGrading (homogeneousKernelGenerators f) n).comap
    (UniversalEnvelopingAlgebra.ofLieEquiv (quotientPresentationEquiv f hf hker)).symm.toLinearMap

@[instance_reducible]
def generatedEnvelopingGradedAlgebra (f : FreeLieAlgebra k X →ₗ⁅k⁆ L)
    (hf : Function.Surjective f) (hker : f.ker.toSubmodule.IsHomogeneous (wordGrading k X)) :
    GradedAlgebra (generatedEnvelopingGrading f hf hker) := by
  letI := envelopingWordGradedAlgebra (homogeneousKernelGenerators f) (fun _ hx => hx.2)
  exact GradedAlgebra.comapEquiv
    (UniversalEnvelopingAlgebra.ofLieEquiv (quotientPresentationEquiv f hf hker)).symm _

instance finiteDimensional_generatedEnvelopingGrading [Finite X]
    (f : FreeLieAlgebra k X →ₗ⁅k⁆ L) (hf : Function.Surjective f)
    (hker : f.ker.toSubmodule.IsHomogeneous (wordGrading k X)) (n : ℕ) :
    FiniteDimensional k (generatedEnvelopingGrading f hf hker n) :=
  FiniteDimensional.of_injective
    (LinearEquiv.ofSubmodule'
      (UniversalEnvelopingAlgebra.ofLieEquiv
        (quotientPresentationEquiv f hf hker)).symm.toLinearEquiv
      (envelopingWordGrading (homogeneousKernelGenerators f) n)).toLinearMap
    (LinearEquiv.ofSubmodule'
      (UniversalEnvelopingAlgebra.ofLieEquiv
        (quotientPresentationEquiv f hf hker)).symm.toLinearEquiv
      (envelopingWordGrading (homogeneousKernelGenerators f) n)).injective

theorem ι_mem_generatedEnvelopingGrading (f : FreeLieAlgebra k X →ₗ⁅k⁆ L)
    (hf : Function.Surjective f) (hker : f.ker.toSubmodule.IsHomogeneous (wordGrading k X))
    {n : ℕ} {x : L} (hx : x ∈ GradedHilbert.rangeGrading (wordGrading k X) f.toLinearMap n) :
    UniversalEnvelopingAlgebra.ι k x ∈ generatedEnvelopingGrading f hf hker n := by
  obtain ⟨y, hy, rfl⟩ := hx
  change (UniversalEnvelopingAlgebra.ofLieEquiv (quotientPresentationEquiv f hf hker)).symm
    (UniversalEnvelopingAlgebra.ι k (f y)) ∈ envelopingWordGrading (homogeneousKernelGenerators f) n
  rw [UniversalEnvelopingAlgebra.ofLieEquiv_symm_ι]
  have hq : (quotientPresentationEquiv f hf hker).symm (f y) =
      HopfAmenability.LieIdeal.quotientMkLieHom
        (relatorIdeal (homogeneousKernelGenerators f)) y := by
    apply (quotientPresentationEquiv f hf hker).injective
    change (quotientPresentationEquiv f hf hker)
      ((quotientPresentationEquiv f hf hker).symm (f y)) =
      (quotientPresentationEquiv f hf hker)
        (HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal (homogeneousKernelGenerators f)) y)
    rw [LieEquiv.apply_symm_apply, quotientPresentationEquiv_mk]
  rw [hq]
  exact ι_mem_envelopingWordGrading _ ⟨y, hy, rfl⟩

end

end FreeLieAlgebra
