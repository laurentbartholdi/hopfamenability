/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.FreeLieGrading
import Amenability.GradedLieQuotient

/-! # Graded presentations by actual homogeneous free Lie relators -/

namespace FreeLieAlgebra

noncomputable section

variable {k X : Type*} [Field k]

def quotientWordGrading (R : Set (FreeLieAlgebra k X)) :
    ℕ → Submodule k (FreeLieAlgebra k X ⧸ relatorIdeal R) :=
  LieIdeal.quotientGrading (wordGrading k X) (relatorIdeal R)

@[instance_reducible]
def quotientWordGradedLieAlgebra (R : Set (FreeLieAlgebra k X))
    (hR : ∀ r ∈ R, ∃ n, r ∈ wordGrading k X n) :
    GradedLieAlgebra (quotientWordGrading R) :=
  LieIdeal.quotientGradedLieAlgebra _ _ (LieIdeal.lieSpan_isHomogeneous _ R hR)

instance finiteDimensional_quotientWordGrading [Finite X]
    (R : Set (FreeLieAlgebra k X)) (n : ℕ) :
    FiniteDimensional k (quotientWordGrading R n) :=
  LieIdeal.finiteDimensional_quotientGrading _ _ _

theorem quotientWordGrading_zero (R : Set (FreeLieAlgebra k X)) :
    quotientWordGrading R 0 = ⊥ :=
  LieIdeal.quotientGrading_zero _ wordGrading_zero _

theorem relatorIdeal_le_degreeGE (R : Set (FreeLieAlgebra k X)) (d : ℕ)
    (hR : ∀ r ∈ R, ∃ n, d ≤ n ∧ r ∈ wordGrading k X n) :
    relatorIdeal R ≤ LieIdeal.degreeGE (wordGrading k X) d := by
  apply LieSubmodule.lieSpan_le.mpr
  intro r hr
  obtain ⟨n, hn, hr⟩ := hR r hr
  exact GradedHilbert.mem_degreeGE _ hn hr

theorem quotientMk_injOn_wordGrading (R : Set (FreeLieAlgebra k X)) {d n : ℕ}
    (hR : ∀ r ∈ R, ∃ m, d ≤ m ∧ r ∈ wordGrading k X m) (hn : n < d) :
    Set.InjOn (HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal R))
      (wordGrading k X n) :=
  GradedHilbert.quotientMk_injOn_piece _ _ (relatorIdeal_le_degreeGE R d hR) hn

theorem quotient_generators_linearIndependent (R : Set (FreeLieAlgebra k X))
    (hR : ∀ r ∈ R, ∃ n, 2 ≤ n ∧ r ∈ wordGrading k X n) :
    LinearIndependent k (fun i : X =>
      HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal R) (of k i)) := by
  apply linearIndependent_of.map_injOn
    (HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal R)).toLinearMap
  apply (quotientMk_injOn_wordGrading R hR (by omega : 1 < 2)).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact of_mem_wordGrading i

theorem quotient_generators_lieSpan (R : Set (FreeLieAlgebra k X)) :
    LieSubalgebra.lieSpan k (FreeLieAlgebra k X ⧸ relatorIdeal R)
      (Set.range (fun i : X =>
        HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal R) (of k i))) = ⊤ := by
  let q := HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal R)
  have h := LieSubalgebra.map_lieSpan (s := Set.range (of k : X → FreeLieAlgebra k X)) q
  rw [lieSpan_generators] at h
  have hq : q.range = ⊤ := by
    apply top_unique
    intro x _
    exact HopfAmenability.LieIdeal.quotientMkLieHom_surjective _ x
  rw [← LieHom.range_eq_map, hq] at h
  simpa only [← Set.range_comp, Function.comp_def] using h.symm

end

end FreeLieAlgebra
