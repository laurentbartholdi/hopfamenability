/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.FinitaryModule

/-! # The half-line cocycle and its periodic cuts -/

@[expose] public section

namespace ExtensiveAmenability.Finitary
noncomputable section

open Words Local MatrixLie
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (k : Type*) [Field k] (w : Word)
local notation "X" => Mat (Op k)
local notation "B" => Mat (ringOf k w)

def half (i : ℤ) : k := if 0 ≤ i then 1 else 0

def P : X := Matrix.diagonal (fun _ => diag (half k))

theorem read_cut (a : B) (p q : Idx) (i j : ℤ) :
    read (p,q,i,j) ⁅a,P k⁆ =
      entry (a p q).val i j * half k j - half k i * entry (a p q).val i j := by
  rw [bracket, map_sub]
  change entry ((embed k w a * P k) p q) i j - entry ((P k * embed k w a) p q) i j = _
  rw [P, Matrix.mul_diagonal, Matrix.diagonal_mul, entry_mul_diag, entry_diag_mul]
  rfl

theorem cut_finite (a : B) : ⁅a,P k⁆ ∈ space k w := by
  obtain ⟨r,hr⟩ := radius a
  apply finite_span k (2*r+1)
  rintro ⟨p,q,i,j⟩ h
  simp only [weight] at h
  rw [read_cut]
  by_cases he : r < (i-j).natAbs
  · rw [(hr p q).band i j he, zero_mul, mul_zero, sub_zero]
  unfold half
  split_ifs <;> first | omega | simp

def cut : B →ₗ[k] space k w where
  toFun a := ⟨_, cut_finite k w a⟩
  map_add' a b := Subtype.ext (add_lie a b (P k))
  map_smul' c a := Subtype.ext (smul_lie c a (P k))

theorem cocycle (a b : B) :
    cut k w ⁅a,b⁆ = ⁅a,cut k w b⁆ - ⁅b,cut k w a⁆ := by
  apply Subtype.ext
  change ⁅⁅a,b⁆,P k⁆ = ⁅a,⁅b,P k⁆⁆ - ⁅b,⁅a,P k⁆⁆
  rw [leibniz_lie a b, add_sub_cancel_right]

def kernel : LieSubalgebra k B where
  toSubmodule := (cut k w).ker
  lie_mem' := by
    intro a b ha hb
    change cut k w a = 0 at ha
    change cut k w b = 0 at hb
    change cut k w ⁅a,b⁆ = 0
    rw [cocycle, ha, hb, lie_zero, lie_zero, sub_zero]

variable {k w}

theorem no_cross {a : B} (ha : a ∈ kernel k w) (p q : Idx) (i j : ℤ)
    (he : entry (a p q).val i j ≠ 0) : 0 ≤ i ↔ 0 ≤ j := by
  have hz : ⁅a,P k⁆ = 0 :=
    congrArg Subtype.val (show cut k w a = 0 from ha)
  have h := read_cut k w a p q i j
  rw [hz, map_zero] at h
  unfold half at h
  split_ifs at h <;> simp only [mul_one, one_mul, mul_zero, zero_mul, zero_sub, sub_zero,
    eq_neg_iff_add_eq_zero] at h <;> first | omega | exact (he h.symm).elim | grind

def Respects (n : ℕ) (a : Op k) : Prop :=
  ∀ i j : ℤ, entry a i j ≠ 0 → ∀ m : ℤ, m*n ≤ i ↔ m*n ≤ j

theorem repeat_cuts {r n : ℕ} {a : B} (ha : a ∈ kernel k w) (hr : LocalMat w r a)
    (hn : ∀ i ∈ offsets (2 * r), ∀ m : ℤ, w (i+m*n) = w i) (p q : Idx) :
    Respects n (a p q).val := by
  intro i j he m
  by_contra hc
  have hb : (i-j).natAbs ≤ r := le_of_not_gt (fun h => he ((hr p q).band i j h))
  have hw : Window w r i (i-m*n) := by
    intro t ht
    have he' := hn (i-m*n+t) (mem_offsets.mpr (by omega)) m
    rw [show i - m*n + t + m*n = i+t by omega] at he'
    exact he'
  have hne : entry (a p q).val (i-m*n) (j-m*n) ≠ 0 := by
    rw [← (hr p q).same i j _ _ (by omega) hw]
    exact he
  have := no_cross ha p q _ _ hne
  omega

theorem Respects.width {n : ℕ} {a : Op k} (ha : Respects n a) (hn : 0 < n)
    {i j : ℤ} (he : entry a i j ≠ 0) : (i-j).natAbs ≤ n := by
  have hp : (0 : ℤ) < n := by omega
  have hi := Int.emod_add_mul_ediv i n
  have h1 := Int.emod_lt_of_pos i hp
  have h2 := Int.emod_nonneg i hp.ne'
  have h3 := ha i j he (i/n)
  have h4 := ha i j he (i/n+1)
  rw [add_mul, one_mul] at h4
  rw [mul_comm (i / _)] at h3 h4
  omega


theorem Respects.mul {n : ℕ} {a b : Op k} (ha : Respects n a) (hb : Respects n b) :
    Respects n (a*b) := by
  intro i j he m
  rw [entry_mul] at he
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hl
  exact (ha i l hx m).trans (hb l j hy m)

/-- In a product preserving all cuts, a new right factor of radius r
needs only the same window of radius n + r, regardless of word length. -/
theorem bounded_mul {n r : ℕ} (hn : 0 < n) {a b : Op k}
    (ha : IsLocal w (n + r) a) (hb : IsLocal w r b)
    (h : Respects n a) (h' : Respects n b) : IsLocal w (n+r) (a*b) where
  band i j hij := by
    by_contra he
    have := (h.mul h').width hn he
    omega
  same i j u v he hw := by
    rw [ha.product, ha.product]
    apply Finset.sum_congr rfl
    intro t _
    rw [← ha.same i (i+t) u (u+t) (by omega) hw]
    by_cases hc : entry a i (i+t) = 0
    · rw [hc, zero_mul, zero_mul]
    have ht := h.width hn hc
    rw [hb.same (i+t) j (u+t) v (by omega) ?_]
    intro x hx
    rw [add_assoc, add_assoc]
    exact hw _ (by omega)


end
end ExtensiveAmenability.Finitary
