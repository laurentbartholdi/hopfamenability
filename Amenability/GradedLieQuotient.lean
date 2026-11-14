/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedTruncation
import Amenability.LieQuotientLift

/-! # Homogeneous Lie quotients and finite intrinsic truncations -/

noncomputable section

namespace GradedHilbert

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

theorem quotientMk_injOn_piece (S : Submodule k V) {d n : ℕ}
    (hS : S ≤ degreeGE G d) (hn : n < d) : Set.InjOn S.mkQ (G n) := by
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  have hmem : x - y ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (x - y) = 0
    rw [map_sub, hxy, sub_self]
  have hz : x - y ∈ degreeGE G d ⊓ G n := ⟨hS hmem, (G n).sub_mem hx hy⟩
  rw [degreeGE_inf_piece G hn] at hz
  exact hz

end GradedHilbert

namespace LieIdeal

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable (G : ℕ → Submodule k L) [GradedLieAlgebra G]

def quotientGrading (I : LieIdeal k L) (n : ℕ) : Submodule k (L ⧸ I) :=
  GradedHilbert.quotientGrading G I.toSubmodule n

@[instance_reducible]
def quotientGradedLieAlgebra (I : LieIdeal k L) (hI : I.toSubmodule.IsHomogeneous G) :
    GradedLieAlgebra (quotientGrading G I) where
  __ := GradedHilbert.quotientDecomposition G I.toSubmodule hI
  bracket_mem := by
    intro i j x y hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨⁅a, b⁆, SetLike.GradedBracket.bracket_mem ha hb, rfl⟩

instance finiteDimensional_quotientGrading [∀ n, FiniteDimensional k (G n)]
    (I : LieIdeal k L) (n : ℕ) : FiniteDimensional k (quotientGrading G I n) := by
  unfold quotientGrading GradedHilbert.quotientGrading
  infer_instance

omit [GradedLieAlgebra G] in
theorem quotientGrading_zero (hG : G 0 = ⊥) (I : LieIdeal k L) :
    quotientGrading G I 0 = ⊥ := by
  simp [quotientGrading, GradedHilbert.quotientGrading, hG]

def truncation (d : ℕ) := L ⧸ degreeGE G d

instance truncationLieRing (d : ℕ) : LieRing (truncation G d) :=
  inferInstanceAs (LieRing (L ⧸ degreeGE G d))

instance truncationLieAlgebra (d : ℕ) : LieAlgebra k (truncation G d) :=
  inferInstanceAs (LieAlgebra k (L ⧸ degreeGE G d))

instance finiteDimensional_truncation [∀ n, FiniteDimensional k (G n)] (d : ℕ) :
    FiniteDimensional k (truncation G d) :=
  GradedHilbert.finiteDimensional_quotient_of_degreeGE_le G (degreeGE G d).toSubmodule d le_rfl

theorem truncation_injOn_piece {d n : ℕ} (hn : n < d) :
    Set.InjOn (HopfAmenability.LieIdeal.quotientMkLieHom (degreeGE G d)) (G n) :=
  GradedHilbert.quotientMk_injOn_piece G _ le_rfl hn

end LieIdeal
