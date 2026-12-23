/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.GradingFiltration

/-! # Transport of filtrations through vector-space equivalences -/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k V V' : Type*} [Field k]
variable [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- Pull a filtration back through an actual vector-space equivalence. -/
def filtrationComap (W : ℕ → Submodule k V') (e : V ≃ₗ[k] V') (n : ℕ) : Submodule k V :=
  (W n).comap e.toLinearMap

/-- A vector-space change of coordinates identifies corresponding filtration layers. -/
def filtrationComapPieceEquiv (W : ℕ → Submodule k V') (e : V ≃ₗ[k] V') (n : ℕ) :
    FiltrationPiece (filtrationComap W e) n ≃ₗ[k] FiltrationPiece W n :=
  LinearEquiv.ofLinearMap
    (filtrationPieceMap (filtrationComap W e) W e.toLinearMap
      (fun _ _ h => by obtain ⟨v, hv, rfl⟩ := h; exact hv) n)
    (filtrationPieceMap W (filtrationComap W e) e.symm.toLinearMap
      (fun j _ h => by
        obtain ⟨v, hv, rfl⟩ := h
        change e (e.symm v) ∈ W j
        simpa using hv) n)
    (by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ v =>
        simp only [LinearMap.comp_apply, filtrationPieceMap_mk, LinearEquiv.coe_coe,
          e.apply_symm_apply, LinearMap.id_apply])
    (by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ v =>
        simp only [LinearMap.comp_apply, filtrationPieceMap_mk, LinearEquiv.coe_coe,
          e.symm_apply_apply, LinearMap.id_apply])

@[simp]
theorem filtrationComapPieceEquiv_mk (W : ℕ → Submodule k V') (e : V ≃ₗ[k] V')
    (n : ℕ) (v : filtrationComap W e n) :
    filtrationComapPieceEquiv W e n (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (⟨e v, v.2⟩ : W n) := rfl

/-- Transport the entire associated graded through a vector-space equivalence. -/
def filtrationComapEquiv (W : ℕ → Submodule k V') (e : V ≃ₗ[k] V') :
    FiltrationGraded (filtrationComap W e) ≃ₗ[k] FiltrationGraded W :=
  DirectSum.congrLinearEquiv (filtrationComapPieceEquiv W e)

@[simp]
theorem filtrationComapEquiv_lof (W : ℕ → Submodule k V') (e : V ≃ₗ[k] V')
    (n : ℕ) (v : filtrationComap W e n) :
    filtrationComapEquiv W e (DirectSum.lof k ℕ _ n (Submodule.Quotient.mk v)) =
      DirectSum.lof k ℕ _ n (Submodule.Quotient.mk (⟨e v, v.2⟩ : W n)) := by
  rw [filtrationComapEquiv, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
  rfl

theorem filtrationComap_antitone (W : ℕ → Submodule k V') (e : V ≃ₗ[k] V')
    (hW : Antitone W) : Antitone (filtrationComap W e) :=
  fun _ _ h => Submodule.comap_mono (hW h)

theorem filtrationComap_zero (W : ℕ → Submodule k V') (e : V ≃ₗ[k] V')
    (hzero : W 0 = ⊤) : filtrationComap W e 0 = ⊤ := by
  simp [filtrationComap, hzero]

theorem filtrationComap_separated (W : ℕ → Submodule k V') (e : V ≃ₗ[k] V')
    (hsep : ⨅ n, W n = ⊥) : ⨅ n, filtrationComap W e n = ⊥ := by
  simp only [filtrationComap, ← Submodule.comap_iInf, hsep, Submodule.comap_bot,
    e.ker]

variable (G : ℕ → Submodule k V') [DirectSum.Decomposition G]

/-- Recover the homogeneous coordinate model after pulling its filtration
back to a possibly nongraded source vector space. -/
def gradingFiltrationComapEquiv (e : V ≃ₗ[k] V') :
    FiltrationGraded (filtrationComap (gradingFiltration G) e) ≃ₗ[k] V' :=
  (filtrationComapEquiv (gradingFiltration G) e).trans (gradingFiltrationEquiv G)

@[simp]
theorem filtrationSymbol_gradingFiltrationComapEquiv (e : V ≃ₗ[k] V')
    (n : ℕ) (v : filtrationComap (gradingFiltration G) e n) :
    filtrationSymbol (gradingFiltrationComapEquiv G e) n v =
      (gradingComponent G n (e v) : V') := by
  change gradingFiltrationEquiv G
    (filtrationComapEquiv (gradingFiltration G) e
      (DirectSum.lof k ℕ _ n (Submodule.Quotient.mk v))) = _
  rw [filtrationComapEquiv_lof, gradingFiltrationEquiv_lof]

variable {V'' : Type*} [AddCommGroup V''] [Module k V'']

theorem filtrationSymbol_trans {W : ℕ → Submodule k V}
    (e : FiltrationGraded W ≃ₗ[k] V') (f : V' ≃ₗ[k] V'') (n : ℕ) (v : W n) :
    filtrationSymbol (e.trans f) n v = f (filtrationSymbol e n v) := rfl

end

end HopfAmenability
