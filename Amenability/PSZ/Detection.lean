/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.PSZ.Sections

/-! # Detecting nonzero ideals using sections

The predicate in `vanishes` may be a union of ideals. We only need closure under
scaling, bracketing with L and taking sections. A nonzero root coefficient
recovers v, via a special commutator in characteristic two. Otherwise induction
on the word and its first digit shows every operator in the family is zero.
-/

@[expose] public section
noncomputable section
namespace HopfAmenability.PSZ
universe u
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k : Type u} [Field k] {p : ℕ}

variable [Fact p.Prime] [CharP k p]

theorem dv : ⁅d k p, v k p⁆ = ((p-1 : ℕ) : k) • lift k p (p-2) (v k p) := by
  have hp := two (p := p)
  conv => lhs; rhs; rw [recursion (pos (p := p))]
  rw [lie_add, dl _ pos, dl _ (by omega : p-1 < p), Nat.cast_zero, zero_smul, zero_add,
    Nat.sub_sub]

theorem dv2 (e : p = 2) : ⁅d k p, v k p⁆ = lift k p 0 (v k p) := by
  subst p
  rw [dv]; simp

/-- In characteristic two a third commutator supplies a term divisible by x. -/
theorem special (e : p = 2) :
    lift k p 1 (⁅v k p, ⁅d k p, v k p⁆⁆) ∈ L k p := by
  let u := ⁅d k p, v k p⁆
  have c : ⁅v k p, u⁆ = lift k p 0 u := by
    change ⁅v k p, ⁅d k p, v k p⁆⁆ = _
    conv => lhs; rhs; rw [dv2 e]
    conv => lhs; lhs; rw [recursion (pos (p := p))]
    rw [add_lie, ll, ll, lie_self]
    have z : lift k p (p-1+0) (0 : Op k) = 0 := by
      apply LinearMap.ext; intro f; funext w
      cases w <;> simp [lift_cons]
    rw [z, add_zero]
  have h := (L k p).lie_mem vm ((L k p).lie_mem vm ((L k p).lie_mem dm vm))
  change ⁅v k p, ⁅v k p, u⁆⁆ ∈ L k p at h
  rw [c] at h
  have du : ⁅d k p, u⁆ = 0 := by
    unfold u
    rw [dv2 e, dl _ pos, Nat.cast_zero, zero_smul]
  have eq : ⁅v k p, lift k p 0 u⁆ = lift k p 1 ⁅v k p, u⁆ := by
    conv => lhs; lhs; rw [recursion (pos (p := p))]
    rw [add_lie, ll, ll, du, show p-1+0=1 by omega]
    have z : lift k p (0+0) (0 : Op k) = 0 := by
      apply LinearMap.ext; intro f; funext w
      cases w <;> simp [lift_cons]
    rw [z, zero_add]
  rwa [eq] at h

omit [Fact p.Prime] [CharP k p] in
theorem tail_zero {x : Op k} (h : x ∈ T k p) (f : V k) :
    x f [] = 0 ∧ ∀ i ≥ p, ∀ w, x f (i::w) = 0 := by
  refine tind (P := fun x => x f [] = 0 ∧ ∀ i ≥ p, ∀ w, x f (i::w) = 0) ?_ ?_ ?_ ?_ h
  · simp
  · intro a b ha hb
    exact ⟨by simp [ha.1, hb.1], fun i hi w => by simp [ha.2 i hi, hb.2 i hi]⟩
  · intro r a ha
    exact ⟨by simp [ha.1], fun i hi w => by simp [ha.2 i hi]⟩
  · intro i hi a ha
    exact ⟨rfl, fun j hj w => by rw [lift_cons, ite_eq_right (by omega)]⟩

/-- A nonzero root action detects the coefficient of x under bracketing. -/
theorem detect {a x : Op k} {r : k} (h : x - r • d k p ∈ T k p) :
    Below ⁅x, lift k p 1 a⁆ (r • a) := by
  obtain ⟨b, _, hb⟩ := tb h
  have z := below_lie hb (belowS (p := p) (by decide : 0 < 1) a)
  rw [sub_lie, smul_lie, dl _ (two (p := p)), Nat.cast_one, one_smul, lie_zero] at z
  intro f
  have e := z f
  rw [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul, below0, LinearMap.zero_apply,
    sub_eq_zero] at e
  exact e

variable {P : Op k → Prop}

omit [Fact p.Prime] in
theorem fall (br : ∀ {x}, P x → P ⁅d k p, x⁆)
    (sc : ∀ (r : k) {x}, P x → P (r • x)) {i : ℕ} (hi : i < p)
    (h : P (lift k p i (v k p))) : P (lift k p 0 (v k p)) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    apply ih (by omega)
    have g := br h
    rw [dl _ hi] at g
    have f := sc ((↑(i+1) : k)⁻¹) g
    rwa [inv_smul_smul₀ (nz (by omega) hi)] at f

theorem fromV (br : ∀ {x}, P x → P ⁅d k p, x⁆)
    (sc : ∀ (r : k) {x}, P x → P (r • x)) (h : P (v k p)) :
    P (lift k p 0 (v k p)) := by
  have g := br h
  rw [dv] at g
  have hp := two (p := p)
  have f := sc (((p-1 : ℕ) : k)⁻¹) g
  rw [inv_smul_smul₀ (nz (by omega) (by omega : p-1 < p))] at f
  exact fall br sc (by omega : p-2 < p) f


theorem vanishes
    (mem : ∀ {x}, P x → x ∈ L k p)
    (br : ∀ {x y}, P x → y ∈ L k p → P ⁅y, x⁆)
    (sc : ∀ (r : k) {x}, P x → P (r • x))
    (sec : ∀ {x a}, P x → a ∈ L k p → Below x a → P a)
    (no : ¬ P (v k p)) {x} (hx : P x) : x = 0 := by
  have hp := two (p := p)
  have inside : ∀ {y}, P y → y ∈ T k p := by
    intro y hy
    obtain ⟨r, hr⟩ := decomp (mem hy)
    by_cases e : r = 0
    · simpa [e] using hr
    have step : ∀ {a}, a ∈ L k p → lift k p 1 a ∈ L k p → P a := by
      intro a ha hl
      have z := sc (-1) (br hy hl)
      rw [neg_one_smul, lie_skew] at z
      have g := sc r⁻¹ (sec z ((L k p).smul_mem r ha) (detect hr))
      rwa [inv_smul_smul₀ e] at g
    exfalso
    apply no
    by_cases e2 : p = 2
    · have hu := (L k p).lie_mem (dm (k := k) (p := p)) vm
      have hc := step ((L k p).lie_mem vm hu) (special e2)
      have us : Below ⁅d k p, v k p⁆ (v k p) := by rw [dv2 e2]; exact below0 _
      exact sec (sec hc hu (below_lie bv us)) vm us
    exact step vm (lower (by omega : p-2 < p) topV 1 (by omega))
  apply LinearMap.ext
  intro f
  funext w
  change x f w = 0
  induction w generalizing x f with
  | nil => exact (tail_zero (inside hx) f).1
  | cons i w ih =>
    by_cases hi : i < p
    · induction i generalizing x f with
      | zero =>
        obtain ⟨a, ha, hb⟩ := tb (inside hx)
        change slice k 0 (x f) w = 0
        rw [hb]
        exact ih (sec hx ha hb) _
      | succ i ii =>
        have z := ii (br hx dm) f (by omega)
        rw [comm, d_cons, ite_eq_left hi, ii hx (d k p f) (by omega), sub_zero, nsmul_eq_mul] at z
        exact (mul_eq_zero.mp z).resolve_left (nz (by omega) hi)
    exact (tail_zero (inside hx) f).2 i (by omega) w

end HopfAmenability.PSZ
