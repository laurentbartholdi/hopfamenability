/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.LieGrowth
public import Mathlib.Algebra.Lie.Prod

/-! # The PSZ action on coefficient functions on finite words -/
@[expose] public section
noncomputable section
namespace HopfAmenability.PSZ
universe u
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (k : Type u) [Field k] (p : ℕ)

abbrev V := List ℕ → k
abbrev Op := Module.End k (V k)

def slice (i : ℕ) : V k →ₗ[k] V k where
  toFun f w := f (i :: w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def d : Op k where
  toFun f
    | [] => 0
    | i :: w => if i+1 < p then (i+1 : ℕ) • f ((i+1)::w) else 0
  map_add' := by
    intros; funext w; cases w <;> simp only [Pi.add_apply, add_zero]
    split <;> simp
  map_smul' := by
    intros; funext w; cases w <;> simp only [Pi.smul_apply, RingHom.id_apply, smul_zero]
    split <;> simp [mul_left_comm]

/-- Multiplication by x^i on the first factor followed by a on the suffix. -/
def lift (i : ℕ) (a : Op k) : Op k where
  toFun f
    | [] => 0
    | j :: w => if i ≤ j ∧ j < p then a (slice k (j-i) f) w else 0
  map_add' := by
    intros; funext w; cases w <;> simp only [Pi.add_apply, add_zero]
    split <;> simp
  map_smul' := by
    intros; funext w; cases w <;> simp only [Pi.smul_apply, RingHom.id_apply, smul_zero]
    split <;> simp

def recV (f : V k) : List ℕ → k
  | [] => 0
  | i :: w => (if i < p then d k p (slice k i f) w else 0) +
      if i = p-1 then recV (slice k 0 f) w else 0

def v : Op k where
  toFun := recV k p
  map_add' := by
    intro f g
    funext w
    induction w generalizing f g with
    | nil => simp [recV]
    | cons i w ih =>
      simp only [Pi.add_apply, recV, map_add, ih]
      split_ifs <;> abel
  map_smul' := by
    intro r f
    funext w
    induction w generalizing f with
    | nil => simp [recV]
    | cons i w ih =>
      simp only [RingHom.id_apply, Pi.smul_apply, recV, map_smul, ih, smul_add]
      split_ifs <;> simp

variable {k p}
theorem recursion (hp : 0 < p) :
    v k p = lift k p 0 (d k p) + lift k p (p-1) (v k p) := by
  apply LinearMap.ext
  intro f
  funext w
  cases w with
  | nil => change (0 : k) = 0 + 0; simp
  | cons i w =>
    change recV k p f (i :: w) = (if 0 ≤ i ∧ i < p then d k p (slice k (i-0) f) w else 0) +
      if p-1 ≤ i ∧ i < p then recV k p (slice k (i-(p-1)) f) w else 0
    rw [recV]
    split_ifs <;> first | omega | simp_all

@[simp] theorem lift_nil (i : ℕ) (a : Op k) (f : V k) : lift k p i a f [] = 0 := rfl
theorem lift_cons (i j : ℕ) (a : Op k) (f : V k) (w : List ℕ) :
    lift k p i a f (j::w) = if i ≤ j ∧ j < p then a (slice k (j-i) f) w else 0 := rfl

theorem slift (i j : ℕ) (a : Op k) (f : V k) :
    slice k j (lift k p i a f) = if i ≤ j ∧ j < p then a (slice k (j-i) f) else 0 := by
  funext w
  change lift k p i a f (j::w) = _
  rw [lift_cons]; split <;> rfl

theorem comm (a b : Op k) (f : V k) (w : List ℕ) :
    ⁅a, b⁆ f w = a (b f) w - b (a f) w := rfl

theorem ll (i j : ℕ) (a b : Op k) :
    ⁅lift k p i a, lift k p j b⁆ = lift k p (i+j) ⁅a, b⁆ := by
  apply LinearMap.ext
  intro f
  funext w
  rw [comm]
  cases w with
  | nil => simp
  | cons n w =>
    simp only [lift_cons, slift, comm, Nat.sub_sub, add_comm j i]
    split_ifs <;> first | omega | simp

theorem d_cons (i : ℕ) (f : V k) (w : List ℕ) :
    d k p f (i::w) = if i+1 < p then (i+1 : ℕ) • f ((i+1)::w) else 0 := rfl

theorem sd (i : ℕ) (f : V k) :
    slice k i (d k p f) = if i+1 < p then (i+1 : k) • slice k (i+1) f else 0 := by
  funext w
  change d k p f (i::w) = _
  rw [d_cons]
  split <;> simp [slice]

variable [CharP k p]

theorem sd' {i : ℕ} (h : i < p) (f : V k) :
    slice k i (d k p f) = (i+1 : k) • slice k (i+1) f := by
  rw [sd]
  split
  · rfl
  · rw [← Nat.cast_succ, show i.succ=p by omega, CharP.cast_eq_zero k p, zero_smul]

theorem dl (i : ℕ) (hi : i < p) (a : Op k) :
    ⁅d k p, lift k p i a⁆ = (i : k) • lift k p (i-1) a := by
  apply LinearMap.ext
  intro f
  funext w
  rw [comm, LinearMap.smul_apply, Pi.smul_apply]
  cases w with
  | nil =>
    change 0 - 0 = _ • (0 : k)
    simp
  | cons j w =>
    by_cases hj : j < p
    · change slice k j (d k p _) w - _ = _
      rw [sd' hj, Pi.smul_apply, slift, lift_cons, lift_cons, sd' (show j-i < p by omega),
        map_smul, Pi.smul_apply]
      by_cases he : j+1 < p
      · simp only [he, hj, and_true, ite_apply, Pi.zero_apply, smul_eq_mul]
        by_cases h : i ≤ j
        · rw [ite_eq_left (show i ≤ j+1 by omega), ite_eq_left h,
            ite_eq_left (show i-1 ≤ j by omega), show j+1-i=j-i+1 by omega, Nat.cast_sub h]
          by_cases hz : i = 0
          · subst i; simp
          rw [show j-(i-1)=j-i+1 by omega]; ring
        · split_ifs <;> first | omega | (rw [show i=j+1 by omega]; simp) | simp
      · have ej : (j : k)+1 = 0 := by
          rw [← Nat.cast_succ, show j.succ=p by omega, CharP.cast_eq_zero k p]
        have h : i ≤ j := by omega
        rw [ej, zero_smul, ite_eq_left (show i ≤ j ∧ j < p by omega),
          ite_eq_left (show i-1 ≤ j ∧ j < p by omega), Nat.cast_sub h]
        by_cases hz : i = 0
        · subst i; simp [ej]
        rw [show j-(i-1)=j-i+1 by omega, show (j:k)-i+1 = -(i:k) by linear_combination ej]
        simp
    · simp only [d_cons, lift_cons]
      split_ifs <;> first | omega | simp


/-- The PSZ algebra generated by the two recursive operators. -/
abbrev L (k : Type u) [Field k] (p : ℕ) :=
  LieSubalgebra.lieSpan k (Op k) ({d k p, v k p} : Set (Op k))

omit [CharP k p] in
theorem dm : d k p ∈ L k p := LieSubalgebra.subset_lieSpan (by simp)
omit [CharP k p] in
theorem vm : v k p ∈ L k p := LieSubalgebra.subset_lieSpan (by simp)

omit [CharP k p] in
theorem high {i : ℕ} (h : p ≤ i) (a : Op k) : lift k p i a = 0 := by
  apply LinearMap.ext
  intro f
  funext w
  cases w with
  | nil => rfl
  | cons j w => rw [lift_cons, ite_eq_right (by omega)]; rfl

end HopfAmenability.PSZ
