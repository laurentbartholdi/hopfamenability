/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Bridge
public import Palomar.Proofs

/-! # The inclusions of Corollary I -/

@[expose] public section

open HopfAmenability Module

namespace ExtensiveAmenability.Hierarchy

universe u
variable (k : Type u) [Field k]

theorem ball_eq {L : Type u} [LieRing L] [LieAlgebra k L] (F : Submodule k L) (n : ℕ) :
    lieBall k F n = lieGrowthBall k F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lieBall, ih, lieGrowthBall_succ, lieExpansion, lieActionSubspace_eq_map₂]
    rfl

theorem map_ball {L Q : Type u} [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
    (f : L →ₗ⁅k⁆ Q) (F : Submodule k L) (n : ℕ) :
    (lieBall k F n).map f.toLinearMap = lieBall k (F.map f.toLinearMap) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lieBall, lieBall, Submodule.map_sup, Submodule.map_map₂, ← ih, Submodule.map₂_map_map]
    congr 2
    exact LinearMap.ext fun x => LinearMap.ext fun y => f.map_lie x y

theorem localGrowth {L : Type u} [LieRing L] [LieAlgebra k L]
    (h : SubexponentialGrowth k L) : HasLocallySubexponentialGrowth k L := by
  rintro S ⟨s, hs⟩
  let F : Submodule k S := Submodule.span k (s : Set S)
  have hF : FiniteDimensional k F := FiniteDimensional.span_of_finite k s.finite_toSet
  refine ⟨F, hF, ?_, ?_⟩
  · apply top_unique
    rw [← hs]
    exact LieSubalgebra.lieSpan_mono Submodule.subset_span
  intro q hq
  obtain ⟨C, hC⟩ := h (F.map S.incl.toLinearMap) (by infer_instance) q hq
  refine ⟨max C 1, by positivity, fun n => ?_⟩
  have hn := hC n
  rw [← map_ball, ← (Submodule.equivMapOfInjective S.incl.toLinearMap
    (fun _ _ e => Subtype.ext e) (lieBall k F n)).finrank_eq, ball_eq] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _))

theorem EL_le_SL (L : Type u) [LieRing L] [LieAlgebra k L]
    (hL : EL k L) : SL k L := by
  unfold EL at hL
  unfold SL
  induction hL with
  | base L h =>
    apply LieClosure.base
    intro F hF q hq
    rcases h with h | h
    · refine ⟨finrank k F, fun n => ?_⟩
      rw [ball_eq, lieGrowthBall_eq_of_isLieAbelian k h]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq.le)
    · refine ⟨finrank k L, fun n => ?_⟩
      exact (Nat.cast_le.mpr (Submodule.finrank_le _)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq.le))
  | equiv L Q e _ ih => exact .equiv L Q e ih
  | subalgebra L S _ ih => exact .subalgebra L S ih
  | quotient L I _ ih => exact .quotient L I ih
  | extension L I _ _ hi hq => exact .extension L I hi hq
  | directedUnion L ι S hd hs _ ih => exact .directedUnion L ι S hd hs ih

theorem SL_le_AL (L : Type u) [LieRing L] [LieAlgebra k L]
    (hL : SL k L) : LieAmenable k L := by
  apply amenable_iff.mpr
  apply isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mpr
  apply isAmenableLieAlgebra_iff_regularActionFolner.mp
  unfold SL at hL
  induction hL with
  | base L h => exact isAmenableLieAlgebra_of_locallySubexponentialGrowth (localGrowth k h)
  | equiv L Q e _ ih => exact palomar_lie_descent e.symm.toLieHom e.symm.injective ih
  | subalgebra L S _ ih => exact palomar_lie_descent S.incl (fun _ _ e => Subtype.ext e) ih
  | quotient L I _ ih =>
    exact isAmenableLieAlgebra_quotient (LieIdeal.quotientMkLieHom I)
      (LieIdeal.quotientMkLieHom_surjective I) ih
  | extension L I _ _ hi hq => exact isAmenableLieAlgebra_extension I hi hq
  | directedUnion L ι S hd hs _ ih => exact isAmenableLieAlgebra_directedUnion S hd hs ih

end ExtensiveAmenability.Hierarchy
