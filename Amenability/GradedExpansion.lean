/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.PrimitiveTransferFiltration

/-! # From weighted expansion to ordinary dimensions in one homogeneous degree -/

namespace HopfAmenability

noncomputable section

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]

/-- The actual span of left products by the listed elements, excluding the
original test space. -/
def primitiveProducts : List H → Submodule k H → Submodule k H
  | [], _ => ⊥
  | x :: xs, E => primitiveProducts xs E ⊔ E.map (LinearMap.mulLeft k x)

instance finiteDimensional_primitiveProducts (xs : List H) (E : Submodule k H)
    [FiniteDimensional k E] : FiniteDimensional k (primitiveProducts xs E) := by
  induction xs with
  | nil => exact inferInstanceAs (FiniteDimensional k (⊥ : Submodule k H))
  | cons x xs ih =>
      change FiniteDimensional k
        (primitiveProducts xs E ⊔ E.map (LinearMap.mulLeft k x) : Submodule k H)
      infer_instance

theorem map_mulLeft_le_primitiveProducts (xs : List H) (x : H) (hx : x ∈ xs)
    (E : Submodule k H) : E.map (LinearMap.mulLeft k x) ≤ primitiveProducts xs E := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_sup_right
    · exact (ih hx).trans le_sup_left

theorem primitiveProducts_le (xs : List H) (E F : Submodule k H)
    (h : ∀ x ∈ xs, E.map (LinearMap.mulLeft k x) ≤ F) : primitiveProducts xs E ≤ F := by
  induction xs with
  | nil => exact bot_le
  | cons x xs ih =>
    exact sup_le (ih (fun y hy => h y (List.mem_cons_of_mem x hy))) (h x (List.mem_cons_self ..))

theorem primitiveHull_eq_sup_products (xs : List H) (E : Submodule k H) :
    primitiveHull xs E = E ⊔ primitiveProducts xs E := by
  induction xs with
  | nil => exact (sup_bot_eq E).symm
  | cons x xs ih => simp only [primitiveHull, primitiveProducts, ih, sup_assoc]

variable (G : ℕ → Submodule k H) [DirectSum.Decomposition G]

omit [DirectSum.Decomposition G] in
theorem primitiveProducts_le_component (xs : List H)
    (hxs : ∀ x ∈ xs, GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k x))
    {E : Submodule k H} {m : ℕ} (hE : E ≤ G m) : primitiveProducts xs E ≤ G (m + 1) := by
  induction xs with
  | nil => exact bot_le
  | cons x xs ih =>
      refine sup_le (ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))) ?_
      rintro _ ⟨e, he, rfl⟩
      exact hxs x (List.mem_cons_self ..) m e (hE he)

variable [∀ n, FiniteDimensional k (G n)]

/-- The coefficient `7/4` in weighted expansion becomes `3/2` for ordinary
dimensions, since the products lie one intrinsic degree above `E`. -/
theorem homogeneous_expansion_of_weighted (xs : List H)
    (hxs : ∀ x ∈ xs, GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k x))
    (E : Submodule k H) [FiniteDimensional k E] {m : ℕ} (hE : E ≤ G m)
    (hexpand : (7 / 4 : ℝ) * GradedHilbert.realMass G E ≤
      GradedHilbert.realMass G (primitiveHull xs E)) :
    3 * Module.finrank k E ≤ 2 * Module.finrank k (primitiveProducts xs E) := by
  have hP := primitiveProducts_le_component G xs hxs hE
  have hdisj := GradedHilbert.disjoint_of_le_components G hE hP (by omega)
  have hmod := GradedHilbert.realMass_sup_add_inf G (GradedHilbert.homogeneous_of_le G hE)
    (GradedHilbert.homogeneous_of_le G hP)
  simp only [hdisj.eq_bot, GradedHilbert.realMass_bot, add_zero] at hmod
  have hmass : GradedHilbert.realMass G (primitiveHull xs E) =
      GradedHilbert.realMass G E + GradedHilbert.realMass G (primitiveProducts xs E) := by
    simpa only [primitiveHull_eq_sup_products] using hmod
  rw [hmass, GradedHilbert.realMass_of_le G hE, GradedHilbert.realMass_of_le G hP,
    pow_succ] at hexpand
  have hw : 0 < (1 / 2 : ℝ) ^ m := by positivity
  have hcancel : (7 / 4 : ℝ) * Module.finrank k E ≤
      (Module.finrank k E : ℝ) + Module.finrank k (primitiveProducts xs E) / 2 := by
    apply (mul_le_mul_iff_right₀ hw).mp
    nlinarith
  have hr : (3 : ℝ) * Module.finrank k E ≤ 2 * Module.finrank k (primitiveProducts xs E) := by
    linarith
  exact_mod_cast hr

end

end HopfAmenability
