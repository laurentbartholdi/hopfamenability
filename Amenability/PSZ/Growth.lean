/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.PSZ.Weights

/-! # Subexponential growth of the PSZ algebra

Compare the manuscript Lie balls with weighted balls. For each rational q > 1,
choose a fixed step t with q^t > p + 1. Beyond a finite initial interval,
contraction saves at least t units of weight, enough to absorb all p sections.
-/

@[expose] public section
noncomputable section
namespace HopfAmenability.PSZ
universe u
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k : Type u} [Field k] {p : ℕ}

open _root_.LieSubalgebra

def F (k : Type u) [Field k] (p : ℕ) :=
  Submodule.span k ({D k p, Vgen k p} : Set (L k p))

theorem fg : FiniteDimensional k (F k p) :=
  FiniteDimensional.span_of_finite k (by simp)

theorem generates : lieSpan k (L k p) (F k p : Set (L k p)) = ⊤ :=
  gen (subset_lieSpan (Submodule.subset_span (by simp)))
    (subset_lieSpan (Submodule.subset_span (by simp)))

theorem base {x : L k p} (h : x ∈ F k p) : Ball k p 3 x.val := by
  induction h using Submodule.span_induction with
  | mem x e =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
    rcases e with rfl|rfl
    · exact .dgen (by decide)
    exact .vgen le_rfl
  | zero => exact .zero _
  | add _ _ _ _ i j => exact .add i j
  | smul r _ _ i => exact .smul r i

theorem step {x : L k p} {y : Op k} {n} (h : x ∈ F k p) (b : Ball k p n y) :
    Ball k p (n+3) ⁅x.val, y⁆ := by
  induction h using Submodule.span_induction with
  | mem x e =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
    rcases e with rfl|rfl
    · exact .ad b (by omega)
    exact .av b le_rfl
  | zero => change Ball _ _ _ ⁅(0 : Op k), y⁆; rw [zero_lie]; exact .zero _
  | add x z _ _ i j =>
    change Ball _ _ _ ⁅x.val+z.val, y⁆
    rw [add_lie]; exact .add i j
  | smul r x _ i =>
    change Ball _ _ _ ⁅r • x.val, y⁆
    rw [smul_lie]; exact .smul r i

theorem compare (n : ℕ) : lieGrowthBall k (F k p) n ≤
    (W k p (3*(n+1))).comap (L k p).incl.toLinearMap := by
  induction n with
  | zero => rw [lieGrowthBall_zero]; exact fun _ h => base h
  | succ n ih =>
    rw [lieGrowthBall_succ, lieExpansion, sup_le_iff, lieActionSubspace_eq_map₂]
    constructor
    · intro x hx
      exact mono (show Ball k p (3*(n+1)) x.val from ih hx) (by omega)
    apply Submodule.map₂_le.2
    intro x hx y hy
    rw [Nat.mul_succ 3 (n+1)]
    exact step hx (show Ball k p (3*(n+1)) y.val from ih hy)

theorem bound (n : ℕ) : sfinrank k (lieGrowthBall k (F k p) n) ≤ rank k p (3*(n+1)) := by
  let B := lieGrowthBall k (F k p) n
  let t : B →ₗ[k] W k p (3*(n+1)) :=
    ((L k p).incl.toLinearMap.comp B.subtype).codRestrict _ (fun x => compare n x.property)
  have := finite (k := k) (p := p) (3*(n+1))
  exact LinearMap.finrank_le_finrank_of_injective (f:=t)
    (by intro x y h; have e := congrArg Subtype.val h; exact Subtype.ext (Subtype.ext e))

variable [Fact p.Prime] [CharP k p]

theorem subexp : IsSubexponentialSequence (rank k p) := by
  intro q hq
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt ((p:ℚ)+1) hq
  have tp : 0 < t := by
    by_contra! e
    rw [show t=0 by omega, pow_zero] at ht
    have : (0:ℚ) ≤ p := by positivity
    linarith
  let N := 4*t+4*p
  let C : ℚ := 1 + ∑ i ∈ Finset.range N, (rank k p i : ℚ)
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, by linarith, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < N
    · have b : (rank k p n : ℚ) ≤ C := by
        have u := Finset.single_le_sum (f:=fun i => (rank k p i : ℚ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr e)
        unfold C; linarith
      exact b.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hq.le))
    have nr : 3*n + 4*p ≤ 4*(n-t) := by unfold N at e; omega
    have hm : 1 ≤ C*q^(n-t) := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hq.le)
    calc
      (rank k p n : ℚ) ≤ 1 + (p:ℚ)*rank k p (n-t) := by exact_mod_cast shrink n (n-t) nr
      _ ≤ C*q^(n-t) + (p:ℚ)*(C*q^(n-t)) :=
        add_le_add hm
          (mul_le_mul_of_nonneg_left (ih (n-t) (by unfold N at e; omega)) (by positivity))
      _ = (p+1 : ℚ)*(C*q^(n-t)) := by ring
      _ ≤ q^t*(C*q^(n-t)) := mul_le_mul_of_nonneg_right ht.le (by linarith)
      _ = C*q^n := by
        rw [← mul_assoc, mul_comm (q^t), mul_assoc, ← pow_add,
          Nat.add_sub_of_le (by unfold N at e; omega)]

/-- The concrete two-generator PSZ algebra has subexponential Lie growth. -/
theorem growth : HasSubexponentialLieGrowth k (L k p) := by
  refine ⟨F k p, fg, generates, ?_⟩
  intro q hq
  obtain ⟨C, hc, h⟩ := IsSubexponentialSequence.comp_mul (rank k p) subexp 3 q hq
  have hq0 : 0 < q := by linarith
  refine ⟨C*q, by positivity, fun n => ?_⟩
  calc
    _ ≤ (rank k p (3*(n+1)) : ℚ) := by exact_mod_cast bound (k := k) (p := p) n
    _ ≤ C*q^(n+1) := h (n+1)
    _ = _ := by rw [pow_succ]; ring

end HopfAmenability.PSZ
