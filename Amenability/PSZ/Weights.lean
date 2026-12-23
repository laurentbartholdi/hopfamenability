/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.PSZ.Involvement

/-! # Weighted contraction of the PSZ action

A bracket with d differentiates a monomial. A bracket with v either adds a
d in its coefficient or adds a v and increases the exponent by p − 1.
This gives the bound in Layer and hence the dimension recurrence in shrink.
-/

@[expose] public section
noncomputable section
namespace HopfAmenability.PSZ
universe u
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k : Type u} [Field k] {p : ℕ}

/-- Weighted right-normed balls, with costs 2 for d and 3 for v. -/
inductive Ball (k : Type u) [Field k] (p : ℕ) : ℕ → Op k → Prop
  | zero (n) : Ball k p n 0
  | add {n x y} : Ball k p n x → Ball k p n y → Ball k p n (x + y)
  | smul {n x} (r : k) : Ball k p n x → Ball k p n (r • x)
  | dgen {n} : 2 ≤ n → Ball k p n (d k p)
  | vgen {n} : 3 ≤ n → Ball k p n (v k p)
  | ad {m n x} : Ball k p m x → m+2 ≤ n → Ball k p n ⁅d k p, x⁆
  | av {m n x} : Ball k p m x → m+3 ≤ n → Ball k p n ⁅v k p, x⁆

def W (k : Type u) [Field k] (p n : ℕ) : Submodule k (Op k) where
  carrier := {x | Ball k p n x}
  zero_mem' := .zero _
  add_mem' := .add
  smul_mem' := fun r _ h => .smul r h

theorem mono {m n} {x : Op k} (h : Ball k p m x) (e : m ≤ n) : Ball k p n x := by
  induction h with
  | zero => exact .zero _
  | add _ _ i j => exact .add (i e) (j e)
  | smul r _ i => exact .smul r (i e)
  | dgen t => exact .dgen (t.trans e)
  | vgen t => exact .vgen (t.trans e)
  | ad h t => exact .ad h (t.trans e)
  | av h t => exact .av h (t.trans e)

/-- A section of exponent i has cost at most 3n/4 + i. -/
inductive Layer (k : Type u) [Field k] (p : ℕ) : ℕ → Op k → Prop
  | zero (n) : Layer k p n 0
  | add {n x y} : Layer k p n x → Layer k p n y → Layer k p n (x + y)
  | smul {n x} (r : k) : Layer k p n x → Layer k p n (r • x)
  | root {n} : 2 ≤ n → Layer k p n (d k p)
  | term {m n i x} : i < p → Ball k p m x → 4*m ≤ 3*n + 4*i → Layer k p n (lift k p i x)

variable [Fact p.Prime] [CharP k p]

theorem contract {n} {x : Op k} (h : Ball k p n x) : Layer k p n x := by
  have hp := two (p := p)
  induction h with
  | zero => exact .zero _
  | add _ _ i j => exact .add i j
  | smul r _ i => exact .smul r i
  | dgen e => exact .root e
  | vgen e =>
    rw [recursion (pos (p := p))]
    exact .add (.term pos (.dgen le_rfl) (by omega))
      (.term (by omega) (.vgen le_rfl) (by omega))
  | ad h e ih =>
    clear h
    induction ih with
    | zero => rw [lie_zero]; exact .zero _
    | add _ _ i j => rw [lie_add]; exact .add (i e) (j e)
    | smul r _ i => rw [lie_smul]; exact .smul r (i e)
    | root => rw [lie_self]; exact .zero _
    | @term m n i x hi b hb =>
      rw [dl _ hi]
      exact .smul _ (.term (by omega) b (by omega))
  | av h e ih =>
    clear h
    induction ih with
    | zero => rw [lie_zero]; exact .zero _
    | add _ _ i j => rw [lie_add]; exact .add (i e) (j e)
    | smul r _ i => rw [lie_smul]; exact .smul r (i e)
    | root t =>
      rw [← lie_skew (v k p) (d k p), dv, ← neg_smul]
      exact .smul _ (.term (by omega) (.vgen le_rfl) (by omega))
    | @term m n i x hi b hb =>
      conv => rhs; lhs; rw [recursion (pos (p := p))]
      rw [add_lie, ll, ll, zero_add]
      refine .add (.term hi (.ad b le_rfl) (by omega)) ?_
      by_cases lt : p-1+i < p
      · exact .term lt (.av b le_rfl) (by omega)
      rw [high (by omega : p ≤ p-1+i)]
      exact .zero _


omit [Fact p.Prime] [CharP k p] in
theorem finite (n : ℕ) : FiniteDimensional k (W k p n) := by
  let G := Submodule.span k ({d k p, v k p} : Set (Op k))
  let a := LieModule.toEnd k (Op k) (Op k)
  have : FiniteDimensional k G := FiniteDimensional.span_of_finite k (by simp)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let B := if n = 0 then (⊥ : Submodule k (Op k)) else W k p (n-1)
    have : FiniteDimensional k B := by
      unfold B
      by_cases e : n = 0
      · rw [ite_eq_left e]; infer_instance
      rw [ite_eq_right e]; exact ih _ (by omega)
    let U := G ⊔ ((B.map (a (d k p))) ⊔ (B.map (a (v k p))))
    suffices W k p n ≤ U from FiniteDimensional.of_injective (Submodule.inclusion this)
      (Submodule.inclusion_injective this)
    have aux {m : ℕ} {x : Op k} (h : Ball k p m x) : m ≤ n → x ∈ U := by
      induction h with
      | zero => exact fun _ => U.zero_mem
      | add _ _ i j => exact fun t => U.add_mem (i t) (j t)
      | smul r _ i => exact fun t => U.smul_mem r (i t)
      | dgen => exact fun _ => (show G ≤ U from le_sup_left) (Submodule.subset_span (by simp))
      | vgen => exact fun _ => (show G ≤ U from le_sup_left) (Submodule.subset_span (by simp))
      | ad h e =>
        intro t
        apply (show B.map (a (d k p)) ≤ U from le_sup_left.trans le_sup_right)
        exact ⟨_, by unfold B; rw [ite_eq_right (by omega)]; exact mono h (by omega), rfl⟩
      | av h e =>
        intro t
        apply (show B.map (a (v k p)) ≤ U from le_sup_right.trans le_sup_right)
        exact ⟨_, by unfold B; rw [ite_eq_right (by omega)]; exact mono h (by omega), rfl⟩
    exact fun _ h => aux h le_rfl

def shift (k : Type u) [Field k] (p i : ℕ) : Op k →ₗ[k] Op k where
  toFun := lift k p i
  map_add' := by
    intro a b; apply LinearMap.ext; intro f; funext w
    cases w <;> simp [lift_cons]
    split <;> simp
  map_smul' := by
    intro r a; apply LinearMap.ext; intro f; funext w
    cases w <;> simp [lift_cons]

def tower (p : ℕ) (B : Submodule k (Op k)) : ℕ → Submodule k (Op k)
  | 0 => Submodule.span k {d k p}
  | i+1 => tower p B i ⊔ B.map (shift k p i)

omit [CharP k p] in
theorem tower_bound (B : Submodule k (Op k)) [FiniteDimensional k B] (n : ℕ) :
    FiniteDimensional k (tower p B n) ∧
    Module.finrank k (tower p B n) ≤ 1 + n * Module.finrank k B := by
  induction n with
  | zero =>
    rw [tower]
    exact ⟨inferInstance, by rw [finrank_span_singleton (nonzeroD (k := k) (p := p))]; simp⟩
  | succ n ih =>
    obtain ⟨h, b⟩ := ih
    rw [tower]
    refine ⟨inferInstance, ?_⟩
    have e := Submodule.finrank_sup_add_finrank_inf_eq (tower p B n) (B.map (shift k p n))
    have t := Submodule.finrank_map_le (shift k p n) B
    rw [Nat.succ_mul]; omega


omit [Fact p.Prime] [CharP k p] in
theorem root_mem (B : Submodule k (Op k)) (n : ℕ) : d k p ∈ tower p B n := by
  induction n with
  | zero => rw [tower]; exact Submodule.subset_span rfl
  | succ n ih => rw [tower]; exact Submodule.mem_sup_left ih

omit [Fact p.Prime] [CharP k p] in
theorem term_mem {B : Submodule k (Op k)} {x} (h : x ∈ B) {i n : ℕ} (hi : i < n) :
    lift k p i x ∈ tower p B n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tower]
    by_cases e : i = n
    · subst i; exact Submodule.mem_sup_right ⟨x, h, rfl⟩
    exact Submodule.mem_sup_left (ih (by omega))

def rank (k : Type u) [Field k] (p n : ℕ) := Module.finrank k (W k p n)

theorem shrink (n m : ℕ) (e : 3 * n + 4 * p ≤ 4 * m) :
    rank k p n ≤ 1 + p * rank k p m := by
  let B := W k p m
  have : FiniteDimensional k B := finite m
  obtain ⟨ft, b⟩ := tower_bound (p := p) B p
  apply le_trans _ b
  apply Submodule.finrank_mono
  intro x hx
  have h := contract (show Ball k p n x from hx)
  clear hx
  induction h with
  | zero => exact Submodule.zero_mem _
  | add _ _ i j => exact Submodule.add_mem _ (i e) (j e)
  | smul r _ i => exact Submodule.smul_mem _ r (i e)
  | root => exact root_mem _ _
  | term hi b t => exact term_mem (B:=B) (mono b (by omega)) hi

end HopfAmenability.PSZ
