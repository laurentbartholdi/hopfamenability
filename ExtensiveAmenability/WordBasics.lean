/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Defs
public import Mathlib.Tactic

/-! # Finite patterns of two-sided words -/

@[expose] public section

namespace ExtensiveAmenability.Words
noncomputable section

abbrev Word := ℤ → Bool

def Toeplitz (w : Word) : Prop :=
  ∀ i, ∃ p : ℕ, 0 < p ∧ ∀ m : ℤ, w (i + m * p) = w i

def Aperiodic (w : Word) : Prop :=
  ∀ d : ℤ, 0 < d → ∃ i, w (i + d) ≠ w i

def block (w : Word) (n : ℕ) (i : ℤ) (t : Fin n) := w (i + t.val)

abbrev Patterns (w : Word) (n : ℕ) := Set.range (block w n)

open Classical in
def complexity (w : Word) (n : ℕ) : ℕ := Fintype.card (Patterns w n)

def atPos (w : Word) (n : ℕ) (i : ℤ) : Patterns w n := ⟨_, i, rfl⟩

theorem common {w : Word} (hw : Toeplitz w) (s : Finset ℤ) :
    ∃ p : ℕ, 0 < p ∧ ∀ i ∈ s, ∀ m : ℤ, w (i + m * p) = w i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨p,hp,he⟩ := ih
    obtain ⟨q,hq,hf⟩ := hw i
    refine ⟨p*q, by positivity, fun j hj m => ?_⟩
    rw [Nat.cast_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [← mul_assoc, hf]
    · rw [mul_comm (p : ℤ), ← mul_assoc, he j hj]

open Classical in
theorem complexity_cover {w : Word} {n : ℕ} {α : Type*} [Fintype α] (code : ℤ → α)
    (h : ∀ i j, code i = code j → block w n i = block w n j) :
    complexity w n ≤ Fintype.card α := by
  choose pos hpos using fun v : Patterns w n => v.property
  apply Fintype.card_le_of_injective (fun v => code (pos v))
  intro u v he
  exact Subtype.ext ((hpos u).symm.trans ((h _ _ he).trans (hpos v)))

def residue (p : ℕ) (hp : 0 < p) (i : ℤ) : Fin p :=
  ⟨(i % p).toNat, by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < p by omega)
    omega⟩

theorem residue_eq {p : ℕ} {hp : 0 < p} {i j : ℤ}
    (h : residue p hp i = residue p hp j) : ∃ m : ℤ, j = i + m * p := by
  have he := congrArg Fin.val h
  simp only [residue] at he
  have hi := Int.emod_nonneg i (show (p : ℤ) ≠ 0 by omega)
  have hj := Int.emod_nonneg j (show (p : ℤ) ≠ 0 by omega)
  refine ⟨j / p - i / p, ?_⟩
  rw [sub_mul, mul_comm (j / _), mul_comm (i / _)]
  have := Int.emod_add_mul_ediv i p
  have := Int.emod_add_mul_ediv j p
  omega

open Classical in
theorem chunks (w : Word) {p n t : ℕ} (hn : 0 < n) (ht : p ≤ n * t) :
    complexity w p ≤ complexity w n ^ t := by
  have he : Fintype.card (Fin t → Patterns w n) = complexity w n ^ t := by
    simp [complexity]
  rw [← he]
  apply complexity_cover (fun i (a : Fin t) => atPos w n (i + (n*a.val : ℕ)))
  intro i j h
  funext x
  have hx := x.isLt.trans_le ht
  let a : Fin t := ⟨x.val / n, (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [mul_comm])⟩
  let b : Fin n := ⟨x.val % n, Nat.mod_lt _ hn⟩
  have e := congrFun (congrArg Subtype.val (congrFun h a)) b
  change w (i + ↑(n*a.val) + b.val) = w (j + ↑(n*a.val) + b.val) at e
  have hab : n*a.val + b.val = x.val := Nat.div_add_mod _ _
  simpa only [add_assoc, ← Nat.cast_add, hab, block] using e


theorem periodic_bound {w : Word} {d : ℤ} (hd : 0 < d) (h : ∀ i, w (i + d) = w i)
    (n : ℕ) : complexity w n ≤ d.toNat := by
  have hp : Function.Periodic w d := h
  rw [← Fintype.card_fin d.toNat]
  apply complexity_cover (residue d.toNat (by omega))
  intro i j he
  obtain ⟨m,rfl⟩ := residue_eq he
  funext x
  unfold block
  rw [Int.toNat_of_nonneg hd.le, add_right_comm]
  simpa only [zsmul_eq_mul, Int.cast_id] using (hp.zsmul m (i + x.val)).symm

theorem aperiodic_of_exp {w : Word} (h : ∀ n : ℕ, 0 < n → 2^n ≤ complexity w n ^ 4) :
    Aperiodic w := by
  intro d hd
  by_contra! hp
  let n := d.toNat ^ 4 + 1
  have h1 := (h n (by unfold n; omega)).trans (Nat.pow_le_pow_left (periodic_bound hd hp n) 4)
  have h2 := Nat.lt_two_pow_self (n := n)
  unfold n at *
  omega


end
end ExtensiveAmenability.Words
