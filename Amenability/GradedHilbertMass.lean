/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hilbert mass of homogeneous subspaces

The mass takes values in `ℝ≥0∞`: no convergence assumption is hidden in a
totalized real `tsum`. All homogeneous components of the ambient space must
be finite dimensional. `componentMass` can be evaluated on any subspace,
but its interpretation as weighted dimension requires `IsHomogeneous`.
In particular it is not the mass of the homogeneous hull of a subspace.
-/

namespace GradedHilbert

noncomputable section

open scoped ENNReal

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
variable [∀ n, FiniteDimensional k (G n)]

/-- The actual degree-`n` intersection, viewed inside the homogeneous piece. -/
def piece (S : Submodule k V) (n : ℕ) : Submodule k (G n) :=
  S.comap (G n).subtype

/-- The weighted sum of dimensions of component intersections. This is the
Hilbert mass only for homogeneous subspaces. It can be infinite. -/
def componentMass (S : Submodule k V) : ℝ≥0∞ :=
  ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n * Module.finrank k (piece G S n)

omit [DirectSum.Decomposition G] [∀ n, FiniteDimensional k (G n)] in
@[simp]
theorem piece_bot (n : ℕ) : piece G (⊥ : Submodule k V) n = ⊥ := by
  apply bot_unique
  intro x hx
  exact Subtype.ext hx

omit [DirectSum.Decomposition G] [∀ n, FiniteDimensional k (G n)] in
@[simp]
theorem piece_inf (S T : Submodule k V) (n : ℕ) :
    piece G (S ⊓ T) n = piece G S n ⊓ piece G T n :=
  Submodule.comap_inf _ _ _

omit [DirectSum.Decomposition G] [∀ n, FiniteDimensional k (G n)] in
theorem piece_mono {S T : Submodule k V} (h : S ≤ T) (n : ℕ) :
    piece G S n ≤ piece G T n :=
  Submodule.comap_mono h

omit [∀ n, FiniteDimensional k (G n)] in
theorem piece_sup {S T : Submodule k V}
    (hS : S.IsHomogeneous G) (hT : T.IsHomogeneous G) (n : ℕ) :
    piece G (S ⊔ T) n = piece G S n ⊔ piece G T n := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hx
    refine Submodule.mem_sup.mpr ⟨DirectSum.decompose G s n, hS n hs,
      DirectSum.decompose G t n, hT n ht, ?_⟩
    apply Subtype.ext
    have heq := congrArg (fun v => (DirectSum.decompose G v n : V)) hst
    simpa [DirectSum.decompose_add, DirectSum.decompose_of_mem_same G x.2] using heq
  · exact sup_le (piece_mono G le_sup_left n) (piece_mono G le_sup_right n)

omit [DirectSum.Decomposition G] in
@[simp]
theorem componentMass_bot : componentMass G (⊥ : Submodule k V) = 0 := by
  simp [componentMass]

omit [DirectSum.Decomposition G] in
theorem componentMass_mono {S T : Submodule k V} (h : S ≤ T) :
    componentMass G S ≤ componentMass G T := by
  apply ENNReal.tsum_le_tsum
  intro n
  gcongr
  exact_mod_cast Submodule.finrank_mono (piece_mono G h n)

/-- Weighted dimension is modular on homogeneous subspaces, even when some
of the masses are infinite. No subtraction of infinite quantities is used. -/
theorem componentMass_sup_add_inf {S T : Submodule k V}
    (hS : S.IsHomogeneous G) (hT : T.IsHomogeneous G) :
    componentMass G (S ⊔ T) + componentMass G (S ⊓ T) =
      componentMass G S + componentMass G T := by
  rw [componentMass, componentMass, componentMass, componentMass,
    ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [piece_sup G hS hT, piece_inf, ← mul_add, ← mul_add, ← Nat.cast_add,
    ← Nat.cast_add, Submodule.finrank_sup_add_finrank_inf_eq]

omit [∀ n, FiniteDimensional k (G n)] in
/-- A homogeneous subspace with all its pieces zero is zero. -/
theorem eq_bot_of_piece_eq_bot {S : Submodule k V} (hS : S.IsHomogeneous G)
    (h : ∀ n, piece G S n = ⊥) : S = ⊥ := by
  apply bot_unique
  intro x hx
  have hz : DirectSum.decompose G x = 0 := by
    apply DirectSum.ext_component k
    intro n
    have hn : DirectSum.decompose G x n ∈ piece G S n := hS n hx
    change DirectSum.decompose G x n = 0
    simpa [h n] using hn
  have := (DirectSum.decompose G).injective (hz.trans (DirectSum.decompose_zero G).symm)
  simpa using this

theorem componentMass_pos {S : Submodule k V} (hS : S.IsHomogeneous G)
    (hne : S ≠ ⊥) : 0 < componentMass G S := by
  obtain ⟨n, hn⟩ : ∃ n, piece G S n ≠ ⊥ := by
    by_contra! h
    exact hne (eq_bot_of_piece_eq_bot G hS h)
  have : Nontrivial (piece G S n) := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hd : 0 < Module.finrank k (piece G S n) := Module.finrank_pos
  calc
    0 < (2 : ℝ≥0∞)⁻¹ ^ n * Module.finrank k (piece G S n) :=
      ENNReal.mul_pos (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hd.ne')
    _ ≤ componentMass G S := ENNReal.le_tsum n

omit [DirectSum.Decomposition G] [∀ n, FiniteDimensional k (G n)] in
/-- Finite-dimensional subspaces have finite component mass. This bound
does not assert any dimension identity for nonhomogeneous subspaces. -/
theorem componentMass_le_twice_finrank (S : Submodule k V) [FiniteDimensional k S] :
    componentMass G S ≤ 2 * Module.finrank k S := by
  calc
    componentMass G S ≤
        ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n * Module.finrank k S := by
      apply ENNReal.tsum_le_tsum
      intro n
      gcongr
      let f : piece G S n →ₗ[k] S :=
        ((G n).subtype.comp (piece G S n).subtype).codRestrict S (fun x => x.2)
      have hf : Function.Injective f := by
        intro x y h
        have hv : ((x : G n) : V) = ((y : G n) : V) :=
          congrArg (fun z : S => (z : V)) h
        exact Subtype.ext (Subtype.ext hv)
      exact_mod_cast LinearMap.finrank_le_finrank_of_injective hf
    _ = 2 * Module.finrank k S := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]

omit [DirectSum.Decomposition G] [∀ n, FiniteDimensional k (G n)] in
theorem componentMass_ne_top (S : Submodule k V) [FiniteDimensional k S] :
    componentMass G S ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by finiteness) (componentMass_le_twice_finrank G S)

omit [∀ n, FiniteDimensional k (G n)] in
theorem piece_eq_bot_of_le_ne {S : Submodule k V} {m n : ℕ}
    (hS : S ≤ G m) (hnm : n ≠ m) : piece G S n = ⊥ := by
  apply bot_unique
  intro x hx
  apply Subtype.ext
  have hzero := DirectSum.decompose_of_mem_ne G (hS hx) hnm.symm
  have hsame := DirectSum.decompose_of_mem_same G x.2
  exact hsame.symm.trans hzero

omit [DirectSum.Decomposition G] [∀ n, FiniteDimensional k (G n)] in
/-- A subspace contained in one piece is linearly equivalent to its
intersection with that piece. -/
def pieceEquivOfLe {S : Submodule k V} {m : ℕ} (hS : S ≤ G m) :
    S ≃ₗ[k] piece G S m where
  toFun x := ⟨⟨x, hS x.2⟩, x.2⟩
  invFun x := ⟨(x : G m), x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ n, FiniteDimensional k (G n)] in
/-- For a space in one intrinsic degree, the Hilbert mass has exactly that
degree's weight. -/
theorem componentMass_of_le {S : Submodule k V} {m : ℕ} (hS : S ≤ G m) :
    componentMass G S = (2 : ℝ≥0∞)⁻¹ ^ m * Module.finrank k S := by
  rw [componentMass, tsum_eq_single m]
  · rw [← (pieceEquivOfLe G hS).finrank_eq]
  · intro n hnm
    rw [piece_eq_bot_of_le_ne G hS hnm, finrank_bot, Nat.cast_zero, mul_zero]

omit [DirectSum.Decomposition G] [∀ n, FiniteDimensional k (G n)] in
/-- The degree shift is multiplicative on mass, including infinite mass.
This form avoids subtraction or division before finiteness is known. -/
theorem shifted_mass (a : ℕ → ℝ≥0∞) (d : ℕ) :
    (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + d) * a n) =
      (2 : ℝ≥0∞)⁻¹ ^ d * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n * a n := by
  calc
    _ = ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ d * ((2 : ℝ≥0∞)⁻¹ ^ n * a n) := by
      apply tsum_congr
      intro n
      rw [pow_add]
      ring
    _ = _ := ENNReal.tsum_mul_left

section Maps

variable {W : Type*} [AddCommGroup W] [Module k W]
variable (H : ℕ → Submodule k W) [DirectSum.Decomposition H]

/-- A degree-preserving map commutes with homogeneous projections. -/
def PreservesComponents (f : V →ₗ[k] W) : Prop :=
  ∀ n x, f (DirectSum.decompose G x n) = (DirectSum.decompose H (f x) n : W)

omit [∀ n, FiniteDimensional k (G n)] in
theorem map_isHomogeneous (f : V →ₗ[k] W) (hf : PreservesComponents G H f)
    {S : Submodule k V} (hS : S.IsHomogeneous G) : (S.map f).IsHomogeneous H := by
  rintro n y ⟨x, hx, rfl⟩
  exact ⟨DirectSum.decompose G x n, hS n hx, hf n x⟩

omit [∀ n, FiniteDimensional k (G n)] in
theorem inf_ker_isHomogeneous (f : V →ₗ[k] W) (hf : PreservesComponents G H f)
    {S : Submodule k V} (hS : S.IsHomogeneous G) : (S ⊓ LinearMap.ker f).IsHomogeneous G := by
  intro n x hx
  refine ⟨hS n hx.1, ?_⟩
  change f (DirectSum.decompose G x n) = 0
  rw [hf n x, (show f x = 0 from hx.2), DirectSum.decompose_zero]
  rfl

omit [∀ n, FiniteDimensional k (G n)] in
theorem preservesComponents_mem (f : V →ₗ[k] W) (hf : PreservesComponents G H f)
    (n : ℕ) {x : V} (hx : x ∈ G n) : f x ∈ H n := by
  have heq := hf n x
  rw [DirectSum.decompose_of_mem_same G hx] at heq
  rw [heq]
  exact (DirectSum.decompose H (f x) n).2

omit [∀ n, FiniteDimensional k (G n)] in
/-- The restriction of a degree-preserving map to a subspace's degree-`n` piece. -/
def pieceMap (f : V →ₗ[k] W) (hf : PreservesComponents G H f)
    (S : Submodule k V) (n : ℕ) : piece G S n →ₗ[k] H n :=
  ((f.comp (G n).subtype).comp (piece G S n).subtype).codRestrict (H n)
    (fun x => preservesComponents_mem G H f hf n (x : G n).2)

omit [∀ n, FiniteDimensional k (G n)] in
theorem range_pieceMap (f : V →ₗ[k] W) (hf : PreservesComponents G H f)
    {S : Submodule k V} (hS : S.IsHomogeneous G) (n : ℕ) :
    LinearMap.range (pieceMap G H f hf S n) = piece H (S.map f) n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨(x : G n), x.2, rfl⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨⟨DirectSum.decompose G x n, hS n hx⟩, ?_⟩
    apply Subtype.ext
    change f (DirectSum.decompose G x n) = (y : W)
    rw [hf n x, hxy]
    exact DirectSum.decompose_of_mem_same H y.2

omit [∀ n, FiniteDimensional k (G n)] in
/-- The kernel of the component map is the actual homogeneous component of
the original map's kernel inside the test subspace. -/
def kerPieceMapEquiv (f : V →ₗ[k] W) (hf : PreservesComponents G H f)
    (S : Submodule k V) (n : ℕ) :
    LinearMap.ker (pieceMap G H f hf S n) ≃ₗ[k] piece G (S ⊓ LinearMap.ker f) n where
  toFun x := ⟨x.1.1, ⟨x.1.2, congrArg (fun y : H n => (y : W)) x.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additivity on degree-preserving exact sequences, expressed as rank
nullity. This identity is valid also for infinite Hilbert mass. -/
theorem componentMass_map_add_ker (f : V →ₗ[k] W) (hf : PreservesComponents G H f)
    {S : Submodule k V} (hS : S.IsHomogeneous G) :
    componentMass H (S.map f) + componentMass G (S ⊓ LinearMap.ker f) = componentMass G S := by
  rw [componentMass, componentMass, componentMass, ← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  have hdim := (pieceMap G H f hf S n).finrank_range_add_finrank_ker
  rw [range_pieceMap G H f hf hS n, (kerPieceMapEquiv G H f hf S n).finrank_eq] at hdim
  rw [← mul_add, ← Nat.cast_add, hdim]

/-- Injective degree-zero maps preserve mass. -/
theorem componentMass_map_of_injective (f : V →ₗ[k] W) (hf : PreservesComponents G H f)
    (hinj : Function.Injective f) {S : Submodule k V} (hS : S.IsHomogeneous G) :
    componentMass H (S.map f) = componentMass G S := by
  have h := componentMass_map_add_ker G H f hf hS
  simpa only [LinearMap.ker_eq_bot.mpr hinj, inf_bot_eq, componentMass_bot, add_zero] using h

omit [∀ n, FiniteDimensional k (G n)] in
/-- A homogeneous injective map of degree `d` multiplies the mass of a
single homogeneous space by `2⁻ᵈ`. The case `d = 1` halves its mass. -/
theorem componentMass_map_shift_of_le (f : V →ₗ[k] W) (hinj : Function.Injective f)
    {S : Submodule k V} {m d : ℕ} (hS : S ≤ G m) (himage : S.map f ≤ H (m + d)) :
    componentMass H (S.map f) = (2 : ℝ≥0∞)⁻¹ ^ d * componentMass G S := by
  let g : S →ₗ[k] W := f.comp S.subtype
  have hrange : LinearMap.range g = S.map f := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hg : Function.Injective g := fun x y h => Subtype.ext (hinj h)
  have hdim : Module.finrank k (S.map f) = Module.finrank k S := by
    rw [← hrange]
    exact LinearMap.finrank_range_of_inj hg
  rw [componentMass_of_le H himage, componentMass_of_le G hS, hdim, pow_add]
  ring

end Maps

end

end GradedHilbert
