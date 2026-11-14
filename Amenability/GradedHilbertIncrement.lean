/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertShift

/-! # Finite Hilbert mass and increments under homogeneous multiplication -/

namespace GradedHilbert

noncomputable section

open scoped ENNReal

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
variable [∀ n, FiniteDimensional k (G n)]

/-- Real-valued mass is defined here only for finite-dimensional subspaces,
whose extended-nonnegative mass has already been proved finite. -/
def realMass (S : Submodule k V) [FiniteDimensional k S] : ℝ :=
  (componentMass G S).toReal

omit [DirectSum.Decomposition G] in
@[simp]
theorem realMass_bot : realMass G (⊥ : Submodule k V) = 0 := by
  simp only [realMass, componentMass_bot, ENNReal.toReal_zero]

omit [∀ n, FiniteDimensional k (G n)] in
theorem homogeneous_of_le {S : Submodule k V} {m : ℕ} (hS : S ≤ G m) :
    S.IsHomogeneous G := by
  intro n x hx
  by_cases hnm : n = m
  · subst n
    rw [DirectSum.decompose_of_mem_same G (hS hx)]
    exact hx
  · rw [DirectSum.decompose_of_mem_ne G (hS hx) (Ne.symm hnm)]
    exact S.zero_mem

omit [∀ n, FiniteDimensional k (G n)] in
theorem disjoint_of_le_components {S T : Submodule k V} {m n : ℕ}
    (hS : S ≤ G m) (hT : T ≤ G n) (hmn : m ≠ n) : Disjoint S T := by
  rw [disjoint_iff_inf_le]
  intro x hx
  exact (DirectSum.decompose_of_mem_same G (hT hx.2)).symm.trans
    (DirectSum.decompose_of_mem_ne G (hS hx.1) hmn)

omit [∀ n, FiniteDimensional k (G n)] in
theorem realMass_of_le {S : Submodule k V} [FiniteDimensional k S] {m : ℕ}
    (hS : S ≤ G m) : realMass G S = (1 / 2 : ℝ) ^ m * Module.finrank k S := by
  unfold realMass
  rw [componentMass_of_le G hS]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast, one_div]

omit [DirectSum.Decomposition G] [∀ n, FiniteDimensional k (G n)] in
theorem realMass_nonneg (S : Submodule k V) [FiniteDimensional k S] :
    0 ≤ realMass G S := ENNReal.toReal_nonneg

omit [DirectSum.Decomposition G] in
theorem realMass_mono {S T : Submodule k V}
    [FiniteDimensional k S] [FiniteDimensional k T] (hST : S ≤ T) :
    realMass G S ≤ realMass G T :=
  ENNReal.toReal_mono (componentMass_ne_top G T) (componentMass_mono G hST)

/-- Proper homogeneous inclusions strictly increase finite Hilbert mass. -/
theorem realMass_strictMono {S T : Submodule k V}
    [FiniteDimensional k S] [FiniteDimensional k T]
    (hS : S.IsHomogeneous G) (hT : T.IsHomogeneous G) (hST : S < T) :
    realMass G S < realMass G T := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank k (piece G S n) < Module.finrank k (piece G T n) := by
    by_contra h
    have hpieces (n : ℕ) : piece G S n = piece G T n :=
      Submodule.eq_of_le_of_finrank_le (piece_mono G hST.le n)
        (le_of_not_gt (fun hn => h ⟨n, hn⟩))
    have hTS : T ≤ S := by
      intro x hx
      apply (hS.mem_iff G).mpr
      intro n
      have hn : DirectSum.decompose G x n ∈ piece G T n := hT n hx
      rwa [← hpieces n] at hn
    exact hST.not_ge hTS
  apply (ENNReal.toReal_lt_toReal (componentMass_ne_top G S) (componentMass_ne_top G T)).mpr
  refine ENNReal.tsum_lt_tsum (i := n) (componentMass_ne_top G S) ?_ ?_
  · intro j
    gcongr
    exact_mod_cast Submodule.finrank_mono (piece_mono G hST.le j)
  · change (2 : ℝ≥0∞)⁻¹ ^ n * Module.finrank k (piece G S n) <
      (2 : ℝ≥0∞)⁻¹ ^ n * Module.finrank k (piece G T n)
    simpa only [mul_comm] using ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)⁻¹ ^ n)
      (b := (Module.finrank k (piece G S n) : ℝ≥0∞))
      (c := (Module.finrank k (piece G T n) : ℝ≥0∞))
      (pow_ne_zero _ (by norm_num)) (by finiteness) (by exact_mod_cast hn)

theorem eq_of_le_of_realMass_eq {S T : Submodule k V}
    [FiniteDimensional k S] [FiniteDimensional k T]
    (hS : S.IsHomogeneous G) (hT : T.IsHomogeneous G) (hST : S ≤ T)
    (heq : realMass G S = realMass G T) : S = T := by
  by_contra hne
  exact (realMass_strictMono G hS hT (lt_of_le_of_ne hST hne)).ne heq

theorem realMass_sup_add_inf {S T : Submodule k V}
    [FiniteDimensional k S] [FiniteDimensional k T]
    (hS : S.IsHomogeneous G) (hT : T.IsHomogeneous G) :
    realMass G (S ⊔ T) + realMass G (S ⊓ T) = realMass G S + realMass G T := by
  have h := congrArg ENNReal.toReal (componentMass_sup_add_inf G hS hT)
  simpa only [realMass, ENNReal.toReal_add (componentMass_ne_top G (S ⊔ T))
      (componentMass_ne_top G (S ⊓ T)),
    ENNReal.toReal_add (componentMass_ne_top G S) (componentMass_ne_top G T)] using h

/-- The image of `Y` modulo `T` embeds in the increase of intersections
with `F`, provided `Y ≤ F` and both `T,Y` lie in the upper space. -/
theorem realMass_sup_sub_le_intersection_increment
    (T Y F B : Submodule k V) [FiniteDimensional k T] [FiniteDimensional k Y]
    [FiniteDimensional k F] [FiniteDimensional k B]
    (hT : T.IsHomogeneous G) (hY : Y.IsHomogeneous G) (hF : F.IsHomogeneous G)
    (hTB : T ≤ B) (hYB : Y ≤ B) (hYF : Y ≤ F) :
    realMass G (T ⊔ Y) - realMass G T ≤
      realMass G (F ⊓ B) - realMass G (F ⊓ T) := by
  have hFT : (F ⊓ T).IsHomogeneous G := fun n _ hx => ⟨hF n hx.1, hT n hx.2⟩
  have hmT := realMass_sup_add_inf G hT hY
  have hmF := realMass_sup_add_inf G hFT hY
  have hle : (F ⊓ T) ⊔ Y ≤ F ⊓ B :=
    sup_le (le_inf inf_le_left (inf_le_right.trans hTB)) (le_inf hYF hYB)
  have hmono := realMass_mono G hle
  have heq : (F ⊓ T) ⊓ Y = T ⊓ Y := by
    ext y
    simp only [Submodule.mem_inf]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hYF h.2, h.1⟩, h.2⟩⟩
  unfold realMass at hmT hmF hmono ⊢
  rw [heq] at hmF
  linarith

variable (H : ℕ → Submodule k W) [DirectSum.Decomposition H]
variable [∀ n, FiniteDimensional k (H n)]

omit [∀ n, FiniteDimensional k (H n)] in
theorem realMass_map_shift_add_ker {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) {S : Submodule k V} [FiniteDimensional k S]
    (hS : S.IsHomogeneous G) :
    realMass H (S.map f) + (1 / 2 : ℝ) ^ d * realMass G (S ⊓ LinearMap.ker f) =
      (1 / 2 : ℝ) ^ d * realMass G S := by
  have h := congrArg ENNReal.toReal (componentMass_map_shift_add_ker G H f hf hS)
  rw [ENNReal.toReal_add (componentMass_ne_top H (S.map f))
    (ENNReal.mul_ne_top (by finiteness) (componentMass_ne_top G (S ⊓ LinearMap.ker f)))] at h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, one_div, realMass] using h

omit [∀ n, FiniteDimensional k (H n)] in
theorem realMass_map_shift {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) {S : Submodule k V} [FiniteDimensional k S]
    (hS : S.IsHomogeneous G) :
    realMass H (S.map f) = (1 / 2 : ℝ) ^ d *
      (realMass G S - realMass G (S ⊓ LinearMap.ker f)) := by
  have h := realMass_map_shift_add_ker G H f hf hS
  nlinarith

omit [∀ n, FiniteDimensional k (G n)] [∀ n, FiniteDimensional k (H n)] in
/-- Preimages of homogeneous spaces under a map of fixed degree remain
homogeneous. No grading on a quotient is needed. -/
theorem raisesDegree_comap_isHomogeneous {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) {T : Submodule k W} (hT : T.IsHomogeneous H) :
    (T.comap f).IsHomogeneous G := by
  intro n x hx
  change f (DirectSum.decompose G x n) ∈ T
  rw [raisesDegree_component G H f hf]
  exact hT (n + d) hx

/-- Exact weighted increment when adjoining the image of a homogeneous map.
The kernel is computed before quotienting by the receiving subspace. -/
theorem realMass_sup_image_sub {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f)
    (S : Submodule k V) [FiniteDimensional k S] (hS : S.IsHomogeneous G)
    (T : Submodule k W) [FiniteDimensional k T] (hT : T.IsHomogeneous H) :
    realMass H (T ⊔ S.map f) - realMass H T =
      (1 / 2 : ℝ) ^ d * (realMass G S - realMass G (S ⊓ T.comap f)) := by
  let J := S ⊓ T.comap f
  have hJ : J.IsHomogeneous G := by
    intro n x hx
    exact ⟨hS n hx.1, raisesDegree_comap_isHomogeneous G H f hf hT n hx.2⟩
  have himage : J.map f = T ⊓ S.map f := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
      exact ⟨hxT, ⟨x, hxS, rfl⟩⟩
    · rintro ⟨hyT, x, hxS, rfl⟩
      exact ⟨x, ⟨hxS, hyT⟩, rfl⟩
  have hker : J ⊓ LinearMap.ker f = S ⊓ LinearMap.ker f := by
    ext x
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, by change f x ∈ T; rw [h.2]; exact T.zero_mem⟩, h.2⟩
  have hs := realMass_map_shift_add_ker G H f hf hS
  have hj := realMass_map_shift_add_ker G H f hf hJ
  have hm := realMass_sup_add_inf H hT (raisesDegree_map_isHomogeneous G H f hf hS)
  change realMass H (T ⊔ S.map f) - realMass H T =
    (1 / 2 : ℝ) ^ d * (realMass G S - realMass G J)
  unfold realMass at hs hj hm ⊢
  rw [himage, hker] at hj
  nlinarith

/-- If the receiving space is enlarged, the lost-image kernel can only
increase. This supplies the inequality on the test-subspace side of transfer. -/
theorem realMass_sup_image_sub_ge {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f)
    (U : Submodule k V) [FiniteDimensional k U] (hU : U.IsHomogeneous G)
    (P T : Submodule k W) [FiniteDimensional k P] (hP : P.IsHomogeneous H)
    (hPT : P ≤ T) :
    (1 / 2 : ℝ) ^ d * (realMass G U - realMass G (U ⊓ T.comap f)) ≤
      realMass H (P ⊔ U.map f) - realMass H P := by
  rw [realMass_sup_image_sub G H f hf U hU P hP]
  have hmono : realMass G (U ⊓ P.comap f) ≤ realMass G (U ⊓ T.comap f) :=
    realMass_mono G (inf_le_inf_left U (Submodule.comap_mono hPT))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hmono _) (by positivity)

end

end GradedHilbert
