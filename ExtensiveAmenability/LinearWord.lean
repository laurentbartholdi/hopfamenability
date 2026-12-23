/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.WordBasics
public import Mathlib.RingTheory.Multiplicity

/-! # A Toeplitz word of linear complexity -/

@[expose] public section

namespace ExtensiveAmenability.Words
noncomputable section

def linear : Word := fun i => decide (multiplicity (2 : ℤ) (3*i+1) % 2 = 0)

theorem valuation {x o : ℤ} {a : ℕ} (he : x = 2 ^ a * o) (ho : ¬ 2 ∣ o) :
    multiplicity (2 : ℤ) x = a := by
  apply multiplicity_eq_of_dvd_of_not_dvd ⟨o, he⟩
  rintro ⟨b,hb⟩
  rw [pow_succ, mul_assoc, he] at hb
  exact ho ⟨b, mul_left_cancel₀ (by positivity) hb⟩

theorem linear_shift {i : ℤ} {n : ℕ} (h : ¬ (2 : ℤ)^n ∣ 3*i+1) (m : ℤ) :
    linear (i + m * 2^n) = linear i := by
  let a := multiplicity (2 : ℤ) (3*i+1)
  obtain ⟨o,he,ho⟩ := (Int.finiteMultiplicity_iff.mpr
    (show (2 : ℤ).natAbs ≠ 1 ∧ 3*i+1 ≠ 0 from ⟨by decide, by omega⟩)).exists_eq_pow_mul_and_not_dvd
  have ha : a < n := lt_of_not_ge (fun hn => h ((pow_dvd_pow _ hn).trans ⟨o,he⟩))
  obtain ⟨b,hb⟩ := pow_dvd_pow (2 : ℤ) (show a+1 ≤ n from ha)
  rw [pow_succ] at hb
  have hx : 3 * (i + m * 2^n) + 1 = 2^a * (o + 2 * (3*m*b)) := by
    rw [hb]
    change 3*i+1 = 2^a * o at he
    linear_combination he
  unfold linear
  rw [valuation hx (by omega)]

theorem linear_toeplitz : Toeplitz linear := by
  intro i
  obtain ⟨n,hn⟩ := (Int.finiteMultiplicity_iff.mpr
    (show (2 : ℤ).natAbs ≠ 1 ∧ 3*i+1 ≠ 0 from ⟨by decide, by omega⟩))
  refine ⟨2^(n+1), by positivity, fun m => ?_⟩
  push_cast
  exact linear_shift hn m

theorem square_mod (a : ℕ) : (3 : ℤ) ∣ 2^a * 2^a - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨4*m+1, ?_⟩
    rw [pow_succ]
    linear_combination 4 * hm

theorem linear_aperiodic : Aperiodic linear := by
  intro d hd
  obtain ⟨o,he,ho⟩ := (Int.finiteMultiplicity_iff.mpr
    (show (2 : ℤ).natAbs ≠ 1 ∧ d ≠ 0 from ⟨by decide, hd.ne'⟩)).exists_eq_pow_mul_and_not_dvd
  let a := multiplicity (2 : ℤ) d
  let p : ℤ := 2^a
  let c := 4*p - 3*(o+2)
  obtain ⟨m,hm⟩ := square_mod a
  change p*p-1 = 3*m at hm
  let i := 4*m+1-p*(o+2)
  have hi : 3*i+1 = 2^a * c := by
    change 3*i+1 = p*c
    unfold i c
    linear_combination -4 * hm
  have hj : 3*(i+d)+1 = 2^(a+1) * (2*p-3) := by
    rw [pow_succ]
    change 3*(i+d)+1 = p*2 * (2*p-3)
    change d = p*o at he
    change 3*i+1 = p*c at hi
    unfold c at hi
    linear_combination hi + 3 * he
  refine ⟨i, ?_⟩
  unfold linear
  rw [valuation hi (by unfold c; omega), valuation hj (by omega)]
  simp only [ne_eq, decide_eq_decide]
  omega


theorem dyadic {n : ℕ} (hn : 0 < n) : ∃ m : ℕ, n ≤ 2^m ∧ 2^m < 2*n := by
  have hex : ∃ m : ℕ, n ≤ 2^m := ⟨n, (Nat.lt_two_pow_self (n := n)).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => simp; omega
  | succ m =>
    have := Nat.find_min hex (show m < Nat.find hex by omega)
    rw [pow_succ]
    omega

theorem exceptional {n m : ℕ} (hn : n ≤ 2 ^ m) (i : ℤ) :
    ∃ b : Bool, ∀ t : Fin n, (2 : ℤ)^m ∣ 3*(i+t.val)+1 → linear (i+t.val) = b := by
  by_cases h : ∃ t : Fin n, (2 : ℤ)^m ∣ 3*(i+t.val)+1
  · obtain ⟨t,ht⟩ := h
    refine ⟨linear (i+t.val), fun u hu => ?_⟩
    have hc : IsCoprime (2 : ℤ) 3 := ⟨-1,1,by norm_num⟩
    have he : (2 : ℤ)^m ∣ (u.val : ℤ) - t.val := by
      apply hc.pow_left.dvd_of_dvd_mul_left
      rw [show 3*((u.val : ℤ)-t.val) = 3*(i+u.val)+1 - (3*(i+t.val)+1) by ring]
      exact dvd_sub hu ht
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by
      rw [Int.natAbs_pow]; norm_num; omega)
    rw [sub_eq_zero.mp hz]
  · exact ⟨false, fun t ht => (h ⟨t,ht⟩).elim⟩

theorem linear_bound (n : ℕ) (hn : 0 < n) : complexity linear n ≤ 4*n := by
  obtain ⟨m,hm,hlt⟩ := dyadic hn
  choose f hf using exceptional hm
  have hp : 0 < (2 : ℕ)^m := by positivity
  refine (complexity_cover (w := linear) (n := n)
    (fun i => (residue (2^m) hp i, f i)) ?_).trans ?_
  · intro i j he
    obtain ⟨hr,hfij⟩ := Prod.mk.inj he
    obtain ⟨q,hq⟩ := residue_eq hr
    push_cast at hq
    funext t
    unfold block
    have hj : j + t.val = i + t.val + q * 2^m := by rw [hq]; ring
    by_cases h : (2 : ℤ)^m ∣ 3*(i+t.val)+1
    · have h' : (2 : ℤ)^m ∣ 3*(j+t.val)+1 := by
        rw [hj, show 3*(i+t.val+q*2^m)+1 = 3*(i+t.val)+1 + (2:ℤ)^m*(3*q) by ring]
        exact dvd_add h (dvd_mul_right _ _)
      rw [hf i t h, hf j t h', hfij]
    · rw [hj, linear_shift h]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega


end
end ExtensiveAmenability.Words
