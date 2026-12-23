/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.LocallyFiniteModule
public import ExtensiveAmenability.SmashProduct
public import ExtensiveAmenability.CommutativeAlgebraGrowth
public import Amenability.AlgebraicModuleAmenability
public import Amenability.FiniteTensorEnvelope

/-! # Følner spaces in locally finite commutative Hopf-module algebras -/

@[expose] public section

open Coalgebra Module TensorProduct
open scoped SmashProductAction

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} {H : Type v} {R : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H] [Ring R] [Algebra k R]
variable [Module H R] [IsScalarTower k H R] [IsHopfModuleAlgebra k H R]

theorem isInvariantSubspace_span_one :
    IsInvariantSubspace (A := H) (k ∙ (1 : R)) := by
  intro a x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_comm a c, IsHopfModuleAlgebra.smul_one (k := k),
    Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1))

theorem IsInvariantSubspace.mul {P Q : Submodule k R}
    (hP : IsInvariantSubspace (A := H) P) (hQ : IsInvariantSubspace (A := H) Q) :
    IsInvariantSubspace (A := H) (P * Q) := by
  intro a x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro r hr s hs
    rw [hopf_smul_mul (ℛ k a)]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mul_mem_mul (hP _ _ hr) (hQ _ _ hs)
  · intro x y hx hy
    rw [smul_add]
    exact (P * Q).add_mem hx hy

theorem IsInvariantSubspace.associativeGrowthBall {P : Submodule k R}
    (hP : IsInvariantSubspace (A := H) P) (n : ℕ) :
    IsInvariantSubspace (A := H) (associativeGrowthBall k P n) := by
  induction n with
  | zero => exact isInvariantSubspace_span_one
  | succ n ih => exact ih.sup (hP.mul ih)

omit [Module H R] [IsScalarTower k H R] [IsHopfModuleAlgebra k H R] in
theorem one_mem_associativeGrowthBall (P : Submodule k R) (n : ℕ) :
    (1 : R) ∈ associativeGrowthBall k P n := by
  induction n with
  | zero => exact Submodule.mem_span_singleton_self 1
  | succ n ih => exact (le_sup_left : associativeGrowthBall k P n ≤ _) ih

omit [Module H R] [IsScalarTower k H R] [IsHopfModuleAlgebra k H R] in
theorem associativeGrowthBall_ne_bot [Nontrivial R] (P : Submodule k R) (n : ℕ) :
    associativeGrowthBall k P n ≠ ⊥ := by
  intro heq
  have h := one_mem_associativeGrowthBall P n
  rw [heq, Submodule.mem_bot] at h
  exact one_ne_zero h

end

section Commutative

variable {k : Type u} {H : Type v} {R : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
variable [Module H R] [IsScalarTower k H R] [IsHopfModuleAlgebra k H R] [Nontrivial R]

/-- A locally finite commutative module algebra is amenable for its smash
action. Invariance of the balls and the existing ratio test suffice. -/
theorem isAlgebraicallyAmenableSmashModule_of_locallyFinite
    (hlocal : IsLocallyFiniteModule (k := k) (A := H) (M := R)) :
    IsAlgebraicallyAmenableModule (k := k) (A := SmashProduct k R H) (Q := R) := by
  intro F hF ε hε
  let : FiniteDimensional k F := hF
  let Ft : Submodule k (R ⊗[k] H) := F.map SmashProduct.tensorEquiv.toLinearMap
  obtain ⟨P, T, hP, hT, hFT⟩ := exists_finite_tensor_envelope Ft
  obtain ⟨V, hVfd, hPV, hVinv⟩ := hlocal P hP
  let : FiniteDimensional k V := hVfd
  have hfd (n : ℕ) : FiniteDimensional k (associativeGrowthBall k V n) :=
    finiteDimensional_associativeGrowthBall (k := k) V n
  have hpos : 0 < sfinrank k (associativeGrowthBall k V 0) := by
    let : FiniteDimensional k (associativeGrowthBall k V 0) := hfd 0
    let : Nontrivial (associativeGrowthBall k V 0) :=
      Submodule.nontrivial_iff_ne_bot.mpr (associativeGrowthBall_ne_bot V 0)
    exact Module.finrank_pos
  obtain ⟨n, hn⟩ := exists_succ_ratio_le_of_subexponential
    (fun n => sfinrank k (associativeGrowthBall k V n)) hpos
    (hasLocallySubexponentialAlgebraGrowth_of_commutative V hVfd) ε hε
  let E := associativeGrowthBall k V n
  let : FiniteDimensional k E := hfd n
  let : FiniteDimensional k (associativeGrowthBall k V (n + 1)) := hfd (n + 1)
  have hbound : algebraModuleExpansion F E ≤ associativeGrowthBall k V (n + 1) := by
    refine sup_le le_sup_left ?_
    rw [Submodule.map₂_le]
    intro x hx y hy
    have hxt : SmashProduct.tensorEquiv x ∈ Ft := Submodule.mem_map_of_mem hx
    obtain ⟨z, hz⟩ := hFT hxt
    have haction : ∀ z : P ⊗[k] T,
        SmashProduct.actionTensorLinear (TensorProduct.mapIncl P T z) y ∈ V * E := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' =>
        simpa only [map_add, LinearMap.add_apply] using (V * E).add_mem hz hz'
      | tmul p t =>
        change (p : R) * ((t : H) • y) ∈ V * E
        exact Submodule.mul_mem_mul (hPV p.property)
          (hVinv.associativeGrowthBall n t y hy)
    apply (le_sup_right : V * E ≤ associativeGrowthBall k V (n + 1))
    have ha := haction z
    rw [hz] at ha
    exact ha
  refine ⟨E, associativeGrowthBall_ne_bot V n, inferInstance, le_trans ?_ hn⟩
  exact_mod_cast Submodule.finrank_mono hbound

end Commutative

end HopfAmenability
