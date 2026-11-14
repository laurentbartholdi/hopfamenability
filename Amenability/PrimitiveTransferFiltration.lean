/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.WeightedPrimitiveTransfer
import Amenability.WeightedDensity

/-! # Telescoping the finite primitive comparison -/

namespace HopfAmenability

noncomputable section

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]

/-- The span of `C` and its left products by a finite list of primitives. -/
def primitiveHull : List H → Submodule k H → Submodule k H
  | [], C => C
  | x :: xs, C => primitiveHull xs C ⊔ C.map (LinearMap.mulLeft k x)

theorem le_primitiveHull (xs : List H) (C : Submodule k H) : C ≤ primitiveHull xs C := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans le_sup_left

theorem primitiveHull_mono (xs : List H) {C D : Submodule k H} (hCD : C ≤ D) :
    primitiveHull xs C ≤ primitiveHull xs D := by
  induction xs with
  | nil => exact hCD
  | cons x xs ih => exact sup_le_sup ih (Submodule.map_mono hCD)

theorem map_mulLeft_le_primitiveHull (xs : List H) (x : H) (hx : x ∈ xs)
    (C : Submodule k H) : C.map (LinearMap.mulLeft k x) ≤ primitiveHull xs C := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_sup_right
    · exact (ih hx).trans le_sup_left

instance finiteDimensional_primitiveHull (xs : List H) (C : Submodule k H)
    [FiniteDimensional k C] : FiniteDimensional k (primitiveHull xs C) := by
  induction xs with
  | nil => exact inferInstanceAs (FiniteDimensional k C)
  | cons x xs ih =>
      change FiniteDimensional k
        (primitiveHull xs C ⊔ C.map (LinearMap.mulLeft k x) : Submodule k H)
      infer_instance

theorem primitiveHull_isSubcoalgebra (xs : List H) (hxs : ∀ x ∈ xs, Bialgebra.IsPrimitiveElem k x)
    (C : Submodule k H) (hC : IsSubcoalgebra C) : IsSubcoalgebra (primitiveHull xs C) := by
  induction xs with
  | nil => exact hC
  | cons x xs ih =>
      exact IsSubcoalgebra.sup_mulLeft_of_primitive x (hxs x (List.mem_cons_self ..)) C _
        hC (ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))) (le_primitiveHull xs C)

variable (G : ℕ → Submodule k H) [DirectSum.Decomposition G]

theorem primitiveHull_isHomogeneous (xs : List H)
    (hxs : ∀ x ∈ xs, GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k x))
    (C : Submodule k H) (hC : C.IsHomogeneous G) : (primitiveHull xs C).IsHomogeneous G := by
  induction xs with
  | nil => exact hC
  | cons x xs ih =>
      exact GradedHilbert.homogeneous_sup G
        (ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)))
        (GradedHilbert.raisesDegree_map_isHomogeneous G G _ (hxs x (List.mem_cons_self ..)) hC)

variable [∀ n, FiniteDimensional k (G n)] [Coalgebra.IsCocomm k H]

omit [Coalgebra.IsCocomm k H] in
/-- The initial comparison, before adding primitive products. -/
theorem weighted_initial_comparison
    (C U T : Submodule k H) [FiniteDimensional k C] [FiniteDimensional k U]
    [FiniteDimensional k T] (hC : IsSubcoalgebra C) (hT : IsSubcoalgebra T)
    (hChom : C.IsHomogeneous G) (hUhom : U.IsHomogeneous G) (hThom : T.IsHomogeneous G)
    (hUC : U ≤ C) (s : ℝ)
    (hsem : ∀ (J : Submodule k H) [FiniteDimensional k J],
      J ≤ C → IsSubcoalgebra J → J.IsHomogeneous G →
      s * (GradedHilbert.realMass G C - GradedHilbert.realMass G J) ≤
        GradedHilbert.realMass G U - GradedHilbert.realMass G (U ⊓ J)) :
    s * (GradedHilbert.realMass G (T ⊔ C) - GradedHilbert.realMass G T) ≤
      GradedHilbert.realMass G (T ⊔ U) - GradedHilbert.realMass G T := by
  have hs := hsem (C ⊓ T) inf_le_left (hC.inf hT)
    (GradedHilbert.homogeneous_inf G hChom hThom)
  have hmC := GradedHilbert.realMass_sup_add_inf G hThom hChom
  have hmU := GradedHilbert.realMass_sup_add_inf G hThom hUhom
  have heq : U ⊓ (C ⊓ T) = T ⊓ U := by
    ext u
    simp only [Submodule.mem_inf]
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hUC h.2, h.1⟩⟩
  unfold GradedHilbert.realMass at hs hmC hmU ⊢
  rw [heq, inf_comm C T] at hs
  have hscaled := congrArg (fun q : ℝ => s * q) hmC
  nlinarith [hscaled]

/-- The finite weighted primitive comparison, including the initial step.
For four primitives this is the manuscript's four-step inequality.
All intermediate full spaces are proved to be homogeneous subcoalgebras. -/
theorem weighted_primitive_comparison
    (xs : List H) (hxs : ∀ x ∈ xs, Bialgebra.IsPrimitiveElem k x)
    (hxsdeg : ∀ x ∈ xs, GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k x))
    (C U T : Submodule k H) [FiniteDimensional k C] [FiniteDimensional k U]
    [FiniteDimensional k T] (hC : IsSubcoalgebra C) (hT : IsSubcoalgebra T)
    (hChom : C.IsHomogeneous G) (hUhom : U.IsHomogeneous G) (hThom : T.IsHomogeneous G)
    (hUC : U ≤ C) (s : ℝ)
    (hsem : ∀ (J : Submodule k H) [FiniteDimensional k J],
      J ≤ C → IsSubcoalgebra J → J.IsHomogeneous G →
      s * (GradedHilbert.realMass G C - GradedHilbert.realMass G J) ≤
        GradedHilbert.realMass G U - GradedHilbert.realMass G (U ⊓ J)) :
    s * (GradedHilbert.realMass G (T ⊔ primitiveHull xs C) - GradedHilbert.realMass G T) ≤
      GradedHilbert.realMass G (T ⊔ primitiveHull xs U) - GradedHilbert.realMass G T := by
  induction xs with
  | nil => exact weighted_initial_comparison G C U T hC hT hChom hUhom hThom hUC s hsem
  | cons x xs ih =>
      have hx := hxs x (List.mem_cons_self ..)
      have hxdeg := hxsdeg x (List.mem_cons_self ..)
      have hxst : ∀ y ∈ xs, Bialgebra.IsPrimitiveElem k y :=
        fun y hy => hxs y (List.mem_cons_of_mem x hy)
      have hxsdt : ∀ y ∈ xs, GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k y) :=
        fun y hy => hxsdeg y (List.mem_cons_of_mem x hy)
      have hi := ih hxst hxsdt
      have hstep := weighted_primitive_transfer_step G x hx hxdeg C U
        (T ⊔ primitiveHull xs C) (T ⊔ primitiveHull xs U) hC
        (hT.sup (primitiveHull_isSubcoalgebra xs hxst C hC)) hChom hUhom
        (GradedHilbert.homogeneous_sup G hThom (primitiveHull_isHomogeneous G xs hxsdt C hChom))
        (GradedHilbert.homogeneous_sup G hThom (primitiveHull_isHomogeneous G xs hxsdt U hUhom))
        hUC ((le_primitiveHull xs C).trans le_sup_right)
        (sup_le_sup_left (primitiveHull_mono xs hUC) T) s hsem
      simp only [primitiveHull, ← sup_assoc]
      nlinarith

end

end HopfAmenability
