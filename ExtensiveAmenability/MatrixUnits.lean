/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic

/-! # Extracting and moving elementary matrices in Lie ideals -/

@[expose] public section

namespace ExtensiveAmenability.MatrixLie
noncomputable section

open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev Idx := Fin 5
abbrev Mat (R : Type*) := Matrix Idx Idx R
variable {k R : Type*} [Field k] [Ring R] [Algebra k R]
variable {i j l m p q : Idx}

theorem fresh (i j p q : Idx) : ∃ r : Idx, r ≠ i ∧ r ≠ j ∧ r ≠ p ∧ r ≠ q := by
  by_contra! h
  have he : ({i,j,p,q} : Finset Idx) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r
    by_contra hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact hr.2.2.2 (h r hr.1 hr.2.1 hr.2.2.1)
  have h1 := Finset.card_insert_le i ({j,p,q} : Finset Idx)
  have h2 := Finset.card_insert_le j ({p,q} : Finset Idx)
  have h3 := Finset.card_insert_le p ({q} : Finset Idx)
  rw [he, Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.card_singleton] at h3
  omega

theorem chain (h : i ≠ l) (a b : R) :
    ⁅single i j a, single j l b⁆ = single i l (a*b) := by
  rw [LieRing.of_associative_ring_bracket, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ h.symm, sub_zero]

theorem triple {A B C Y : Mat R} (hab : A * B = 0) (hba : B * A = 0)
    (hac : A * C = 0) (hca : C * A = 0) (hcb : C * B = 0) :
    ⁅⁅⁅A,Y⁆,B⁆,C⁆ = A * Y * (B*C) := by
  simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul]
  simp only [mul_assoc Y A B, hab, mul_zero, ← mul_assoc B A Y, hba, zero_mul,
    sub_zero, zero_sub, sub_neg_eq_add]
  rw [mul_assoc B (Y*A) C, mul_assoc Y A C, hac,
    ← mul_assoc C (A*Y) B, ← mul_assoc C A Y, hca, ← mul_assoc C B (Y*A), hcb]
  simp [mul_assoc]

def Stable (J : Submodule k (Mat R)) : Prop :=
  ∀ i j : Idx, i ≠ j → ∀ a : R, ∀ Y ∈ J, ⁅single i j a, Y⁆ ∈ J

variable {J : Submodule k (Mat R)}

theorem Stable.right (h : Stable J) (hij : i ≠ j) (a : R) {Y : Mat R} (hy : Y ∈ J) :
    ⁅Y,single i j a⁆ ∈ J := by
  rw [← neg_neg ⁅Y,_⁆, lie_skew]
  exact J.neg_mem (h i j hij a Y hy)

theorem Stable.extract (h : Stable J) (hij : i ≠ j) {Y : Mat R} (hy : Y ∈ J) :
    ∃ p q : Idx, p ≠ q ∧ single p q (Y i j) ∈ J := by
  obtain ⟨u,ui,uj,_,_⟩ := fresh i j i j
  obtain ⟨v,vi,vj,vu,_⟩ := fresh i j u u
  obtain ⟨t,ti,tj,tu,tv⟩ := fresh i j u v
  have hx := h.right tv.symm 1 (h.right vj.symm 1 (h u i ui 1 Y hy))
  rw [triple (single_mul_single_of_ne _ _ _ _ hij _)
    (single_mul_single_of_ne _ _ _ _ vu _)
    (single_mul_single_of_ne _ _ _ _ vi.symm _)
    (single_mul_single_of_ne _ _ _ _ tu _)
    (single_mul_single_of_ne _ _ _ _ tj _),
    single_mul_single_same, single_mul_mul_single, one_mul, one_mul, mul_one] at hx
  exact ⟨u,t,tu.symm,hx⟩

theorem Stable.moveRow (h : Stable J) (hpj : p ≠ j) {a : R}
    (ha : single i j a ∈ J) : single p j a ∈ J := by
  by_cases he : p = i
  · rwa [he]
  simpa only [chain hpj, one_mul] using h p i he 1 _ ha

theorem Stable.moveCol (h : Stable J) (hiq : i ≠ q) {a : R}
    (ha : single i j a ∈ J) : single i q a ∈ J := by
  by_cases he : j = q
  · rwa [← he]
  simpa only [chain hiq, mul_one] using h.right he 1 ha

theorem Stable.move (h : Stable J) (hpq : p ≠ q) {a : R}
    (ha : single i j a ∈ J) : single p q a ∈ J := by
  obtain ⟨r,_,rj,_,rq⟩ := fresh i j p q
  exact h.moveRow hpq (h.moveCol rq (h.moveRow rj ha))

def coefficients (J : Submodule k (Mat R)) : Submodule k R :=
  ⨅ i : Idx, ⨅ j : Idx, ⨅ _ : i ≠ j, J.comap (singleLinearMap k i j)

theorem mem_coeff {a : R} : a ∈ coefficients J ↔ ∀ i j : Idx, i ≠ j → single i j a ∈ J := by
  simp only [coefficients, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

def Full (k R : Type*) [Field k] [Ring R] [Algebra k R] : Prop :=
  ∀ J : Submodule k R, (∀ b x, x ∈ J → b * x ∈ J) → (∀ b x, x ∈ J → x * b ∈ J) →
    ∀ c ∈ J, c ≠ 0 → (1 : R) ∈ J

theorem Stable.all (h : Stable J) (hf : Full k R) (hij : i ≠ j)
    {Y : Mat R} (hy : Y ∈ J) (hne : Y i j ≠ 0) (hpq : p ≠ q) (b : R) :
    single p q b ∈ J := by
  obtain ⟨u,v,_,hu⟩ := h.extract hij hy
  have hl (a x : R) (hx : x ∈ coefficients J) : a*x ∈ coefficients J := by
    apply mem_coeff.mpr
    intro r s hrs
    obtain ⟨t,tr,ts,_,_⟩ := fresh r s r s
    rw [← chain (j := t) hrs]
    exact h r t tr.symm a _ (mem_coeff.mp hx t s ts)
  have hr (a x : R) (hx : x ∈ coefficients J) : x*a ∈ coefficients J := by
    apply mem_coeff.mpr
    intro r s hrs
    obtain ⟨t,tr,ts,_,_⟩ := fresh r s r s
    rw [← chain (j := t) hrs]
    exact h.right ts a (mem_coeff.mp hx r t tr.symm)
  have hone := hf _ hl hr (Y i j) (mem_coeff.mpr fun _ _ h' => h.move h' hu) hne
  simpa using mem_coeff.mp (hl b 1 hone) p q hpq


theorem Stable.commutes (h : Stable J)
    (hz : ∀ Y ∈ J, ∀ i j, i ≠ j → Y i j = 0) {Y : Mat R} (hy : Y ∈ J)
    (hij : i ≠ j) (a : R) : ⁅single i j a, Y⁆ = 0 := by
  ext p q
  by_cases he : p = q
  · subst q
    rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.zero_apply]
    by_cases hp : p = i
    · subst p
      rw [single_mul_apply_same, mul_single_apply_of_ne _ _ _ _ _ hij,
        hz Y hy j i hij.symm, mul_zero, sub_zero]
    by_cases hq : p = j
    · subst p
      rw [mul_single_apply_same, single_mul_apply_of_ne _ _ _ _ _ hp,
        hz Y hy j i hij.symm, zero_mul, sub_zero]
    rw [single_mul_apply_of_ne _ _ _ _ _ hp, mul_single_apply_of_ne _ _ _ _ _ hq, sub_zero]
  exact hz _ (h i j hij a Y hy) p q he


end
end ExtensiveAmenability.MatrixLie
