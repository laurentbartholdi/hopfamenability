/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertMass
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.Tuple.Basic

/-! # Weighted dimension and coordinate layers of finite free modules -/

namespace GradedVector

noncomputable section

open scoped ENNReal

section Linear

variable (R : Type*) {V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

def headLinear {r : ℕ} : (Fin (r + 1) → V) →ₗ[R] V where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tailLinear {r : ℕ} : (Fin (r + 1) → V) →ₗ[R] (Fin r → V) where
  toFun v := fun i => v i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dropHead {r : ℕ} (D : Submodule R (Fin (r + 1) → V)) : Submodule R (Fin r → V) :=
  (D ⊓ LinearMap.ker (headLinear R)).map (tailLinear R)

end Linear

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V)

def inclusion (j r : ℕ) : (Fin r → G j) →ₗ[k] (Fin r → V) where
  toFun v := fun i => v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An actual homogeneous intersection, written as a subspace of a finite
power of the homogeneous component. -/
def piece {r : ℕ} (D : Submodule k (Fin r → V)) (j : ℕ) : Submodule k (Fin r → G j) :=
  D.comap (inclusion G j r)

def mass {r : ℕ} (D : Submodule k (Fin r → V)) : ℝ≥0∞ :=
  ∑' j, (2 : ℝ≥0∞)⁻¹ ^ j * Module.finrank k (piece G D j)

/-- Closure under simultaneous coordinate projections. -/
def ComponentsClosed (P : ℕ → V →ₗ[k] V) {r : ℕ}
    (D : Submodule k (Fin r → V)) : Prop :=
  ∀ j v, v ∈ D → (fun i => P j (v i)) ∈ D

def power (C : Submodule k V) (r : ℕ) : Submodule k (Fin r → V) :=
  Submodule.pi Set.univ (fun _ => C)

@[simp]
theorem mem_power (C : Submodule k V) {r : ℕ} (v : Fin r → V) :
    v ∈ power C r ↔ ∀ i, v i ∈ C := by
  simp [power]

theorem componentsClosed_head (P : ℕ → V →ₗ[k] V) {r : ℕ}
    (D : Submodule k (Fin (r + 1) → V)) (hD : ComponentsClosed P D) :
    ∀ j x, x ∈ D.map (headLinear k) → P j x ∈ D.map (headLinear k) := by
  rintro j x ⟨v, hv, rfl⟩
  exact ⟨(fun i => P j (v i)), hD j v hv, rfl⟩

theorem componentsClosed_drop (P : ℕ → V →ₗ[k] V) {r : ℕ}
    (D : Submodule k (Fin (r + 1) → V)) (hD : ComponentsClosed P D) :
    ComponentsClosed P (dropHead k D) := by
  rintro j x ⟨v, ⟨hv, hv0⟩, rfl⟩
  refine ⟨(fun i => P j (v i)), ⟨hD j v hv, ?_⟩, rfl⟩
  change P j (v 0) = 0
  rw [show v 0 = 0 from hv0, map_zero]

theorem componentsClosed_inf_power (P : ℕ → V →ₗ[k] V) {r : ℕ}
    (D : Submodule k (Fin r → V)) (hD : ComponentsClosed P D)
    (C : Submodule k V) (hC : ∀ j x, x ∈ C → P j x ∈ C) :
    ComponentsClosed P (D ⊓ power C r) := by
  intro j v hv
  refine ⟨hD j v hv.1, ?_⟩
  exact (mem_power _ _).mpr (fun i => hC j (v i) ((mem_power C v).mp hv.2 i))

theorem head_map_inf_power_le {r : ℕ} (D : Submodule k (Fin (r + 1) → V))
    (C : Submodule k V) :
    (D ⊓ power C (r + 1)).map (headLinear k) ≤ D.map (headLinear k) ⊓ C := by
  rintro _ ⟨v, ⟨hv, hvC⟩, rfl⟩
  exact ⟨⟨v, hv, rfl⟩, (mem_power C v).mp hvC 0⟩

theorem drop_inf_power_le {r : ℕ} (D : Submodule k (Fin (r + 1) → V))
    (C : Submodule k V) :
    dropHead k (D ⊓ power C (r + 1)) ≤ dropHead k D ⊓ power C r := by
  rintro _ ⟨v, ⟨⟨hv, hvC⟩, hv0⟩, rfl⟩
  refine ⟨⟨v, ⟨hv, hv0⟩, rfl⟩, ?_⟩
  exact (mem_power _ _).mpr (fun i => (mem_power C v).mp hvC i.succ)

@[simp]
theorem mass_zero (D : Submodule k (Fin 0 → V)) : mass G D = 0 := by
  have hzero (j : ℕ) : piece G D j = ⊥ := by
    apply bot_unique
    intro v _
    exact Subsingleton.elim v 0
  simp [mass, hzero]

/-- Homogeneous components of a coordinate power are powers of the actual
homogeneous intersection, with no increase of its dimension by a hull. -/
def piecePowerEquiv (C : Submodule k V) (r j : ℕ) :
    piece G (power C r) j ≃ₗ[k] (Fin r → GradedHilbert.piece G C j) where
  toFun v := fun i => ⟨v.1 i, (mem_power C (inclusion G j r v.1)).mp v.2 i⟩
  invFun v := ⟨(fun i => (v i).1),
    (mem_power _ _).mpr (fun i => (v i).2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def headPieceMap {r : ℕ} (D : Submodule k (Fin (r + 1) → V)) (j : ℕ) :
    piece G D j →ₗ[k] G j :=
  (headLinear k).comp (piece G D j).subtype

theorem range_headPieceMap (P : ℕ → V →ₗ[k] V)
    (hPmem : ∀ j x, P j x ∈ G j) (hPid : ∀ j x, x ∈ G j → P j x = x)
    {r : ℕ} (D : Submodule k (Fin (r + 1) → V)) (hD : ComponentsClosed P D) (j : ℕ) :
    LinearMap.range (headPieceMap G D j) = GradedHilbert.piece G (D.map (headLinear k)) j := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨inclusion G j (r + 1) u.1, u.2, rfl⟩
  · intro z hz
    obtain ⟨v, hv, hvz⟩ := hz
    let u : Fin (r + 1) → G j := fun i => ⟨P j (v i), hPmem j (v i)⟩
    refine ⟨⟨u, hD j v hv⟩, ?_⟩
    apply Subtype.ext
    change P j (v 0) = (z : V)
    have hvz' : v 0 = (z : V) := hvz
    rw [hvz']
    exact hPid j z z.2

/-- Removing the zero head identifies the kernel of the head projection
with the corresponding homogeneous component of the tail layer. -/
def headKernelEquiv {r : ℕ} (D : Submodule k (Fin (r + 1) → V)) (j : ℕ) :
    LinearMap.ker (headPieceMap G D j) ≃ₗ[k] piece G (dropHead k D) j where
  toFun x := ⟨tailLinear k x.1.1, by
    refine ⟨inclusion G j (r + 1) x.1.1, ⟨x.1.2, ?_⟩, rfl⟩
    change ((x.1.1 0 : G j) : V) = 0
    exact congrArg (fun y : G j => (y : V)) x.2⟩
  invFun y := ⟨⟨Fin.cons (0 : G j) y.1, by
      obtain ⟨v, ⟨hv, hv0⟩, hvy⟩ := y.2
      have heq : inclusion G j (r + 1) (Fin.cons (0 : G j) y.1) = v := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hv0.symm
        · exact (congrArg (fun w : Fin r → V => w i) hvy).symm
      change inclusion G j (r + 1) (Fin.cons (0 : G j) y.1) ∈ D
      rw [heq]
      exact hv⟩, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact x.2.symm
  right_inv _ := rfl

variable [∀ j, FiniteDimensional k (G j)]

/-- Finite coordinate powers multiply mass by their rank. -/
theorem mass_power (C : Submodule k V) (r : ℕ) :
    mass G (power C r) = r * GradedHilbert.componentMass G C := by
  have hdim (j : ℕ) : Module.finrank k (piece G (power C r) j) =
      r * Module.finrank k (GradedHilbert.piece G C j) := by
    rw [(piecePowerEquiv G C r j).finrank_eq, Module.finrank_pi_fintype]
    simp
  unfold mass GradedHilbert.componentMass
  calc
    _ = ∑' j, (r : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ ^ j * Module.finrank k (GradedHilbert.piece G C j)) := by
      apply tsum_congr
      intro j
      rw [hdim, Nat.cast_mul]
      ring
    _ = _ := ENNReal.tsum_mul_left

/-- Coordinate-layer additivity of weighted dimension. -/
theorem mass_split (P : ℕ → V →ₗ[k] V)
    (hPmem : ∀ j x, P j x ∈ G j) (hPid : ∀ j x, x ∈ G j → P j x = x)
    {r : ℕ} (D : Submodule k (Fin (r + 1) → V)) (hD : ComponentsClosed P D) :
    mass G D = GradedHilbert.componentMass G (D.map (headLinear k)) + mass G (dropHead k D) := by
  rw [mass, GradedHilbert.componentMass, mass, ← ENNReal.tsum_add]
  apply tsum_congr
  intro j
  have hdim := (headPieceMap G D j).finrank_range_add_finrank_ker
  rw [range_headPieceMap G P hPmem hPid D hD j, (headKernelEquiv G D j).finrank_eq] at hdim
  rw [← mul_add, ← Nat.cast_add, hdim]

theorem mass_mono {r : ℕ} {D E : Submodule k (Fin r → V)} (hDE : D ≤ E) :
    mass G D ≤ mass G E := by
  apply ENNReal.tsum_le_tsum
  intro j
  gcongr
  exact_mod_cast Submodule.finrank_mono (Submodule.comap_mono hDE : piece G D j ≤ piece G E j)

section RestrictScalars

variable {R : Type*} [Semiring R] [Module R V] [SMul k R] [IsScalarTower k R V]

theorem restrictScalars_head_map {r : ℕ} (D : Submodule R (Fin (r + 1) → V)) :
    (D.map (headLinear R)).restrictScalars k = (D.restrictScalars k).map (headLinear k) := by
  ext x
  rfl

theorem restrictScalars_dropHead {r : ℕ} (D : Submodule R (Fin (r + 1) → V)) :
    (dropHead R D).restrictScalars k = dropHead k (D.restrictScalars k) := by
  ext x
  rfl

/-- Coordinate filtration lifts any rank-one density estimate to every
finite free module. The denominator stays the mass of the rank-one ambient
space. Only inclusions of intersection layers are used. -/
theorem density_of_rank_one (P : ℕ → V →ₗ[k] V)
    (hPmem : ∀ j x, P j x ∈ G j) (hPid : ∀ j x, x ∈ G j → P j x = x)
    (C : Submodule k V) (hC : ∀ j x, x ∈ C → P j x ∈ C) (M : ℝ≥0∞)
    (hbase : ∀ J : Submodule R V,
      (∀ j x, x ∈ J.restrictScalars k → P j x ∈ J.restrictScalars k) →
      GradedHilbert.componentMass G (J.restrictScalars k ⊓ C) ≤
        (GradedHilbert.componentMass G (J.restrictScalars k) / M) *
          GradedHilbert.componentMass G C) :
    ∀ {r : ℕ} (D : Submodule R (Fin r → V)), ComponentsClosed P (D.restrictScalars k) →
      mass G (D.restrictScalars k ⊓ power C r) ≤
        (mass G (D.restrictScalars k) / M) * GradedHilbert.componentMass G C := by
  intro r
  induction r with
  | zero => intro D _; simp
  | succ r ih =>
      intro D hD
      let J := D.map (headLinear R)
      let T := dropHead R D
      have hJ : ∀ j x, x ∈ J.restrictScalars k → P j x ∈ J.restrictScalars k := by
        rw [restrictScalars_head_map]
        exact componentsClosed_head P (D.restrictScalars k) hD
      have hT : ComponentsClosed P (T.restrictScalars k) := by
        rw [restrictScalars_dropHead]
        exact componentsClosed_drop P (D.restrictScalars k) hD
      have hE := componentsClosed_inf_power P (D.restrictScalars k) hD C hC
      have hsplit := mass_split G P hPmem hPid (D.restrictScalars k) hD
      rw [← restrictScalars_head_map, ← restrictScalars_dropHead] at hsplit
      have hhead : (D.restrictScalars k ⊓ power C (r + 1)).map (headLinear k) ≤
          J.restrictScalars k ⊓ C := by
        rw [restrictScalars_head_map]
        exact head_map_inf_power_le (D.restrictScalars k) C
      have htail : dropHead k (D.restrictScalars k ⊓ power C (r + 1)) ≤
          T.restrictScalars k ⊓ power C r := by
        rw [restrictScalars_dropHead]
        exact drop_inf_power_le (D.restrictScalars k) C
      calc
        _ = GradedHilbert.componentMass G
              ((D.restrictScalars k ⊓ power C (r + 1)).map (headLinear k)) +
            mass G (dropHead k (D.restrictScalars k ⊓ power C (r + 1))) :=
          mass_split G P hPmem hPid _ hE
        _ ≤ GradedHilbert.componentMass G (J.restrictScalars k ⊓ C) +
            mass G (T.restrictScalars k ⊓ power C r) :=
          add_le_add (GradedHilbert.componentMass_mono G hhead) (mass_mono G htail)
        _ ≤ (GradedHilbert.componentMass G (J.restrictScalars k) / M) *
              GradedHilbert.componentMass G C +
            (mass G (T.restrictScalars k) / M) * GradedHilbert.componentMass G C :=
          add_le_add (hbase J hJ) (ih T hT)
        _ = ((GradedHilbert.componentMass G (J.restrictScalars k) +
              mass G (T.restrictScalars k)) / M) * GradedHilbert.componentMass G C := by
          simp only [div_eq_mul_inv, add_mul]
        _ = _ := by rw [← hsplit]

end RestrictScalars

end

end GradedVector
