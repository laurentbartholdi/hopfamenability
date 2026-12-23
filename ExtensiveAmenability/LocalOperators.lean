/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.WordBasics
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Banded operators with coefficients determined by finite windows -/

@[expose] public section

namespace ExtensiveAmenability.Local
noncomputable section

open Words Module

abbrev V (k : Type*) [Field k] := ℤ →₀ k
abbrev Op (k : Type*) [Field k] := Module.End k (V k)

variable {k : Type*} [Field k] {w : Word} {r s : ℕ} {a b : Op k}

def vec (k : Type*) [Field k] (j : ℤ) : V k := Finsupp.single j 1
def entry (a : Op k) (i j : ℤ) : k := a (vec k j) i

@[simp] theorem entry_add (a b : Op k) (i j : ℤ) :
    entry (a+b) i j = entry a i j + entry b i j := rfl
@[simp] theorem entry_sub (a b : Op k) (i j : ℤ) :
    entry (a-b) i j = entry a i j - entry b i j := rfl
@[simp] theorem entry_smul (c : k) (a : Op k) (i j : ℤ) :
    entry (c • a) i j = c * entry a i j := rfl
@[simp] theorem entry_zero (i j : ℤ) : entry (0 : Op k) i j = 0 := rfl
@[simp] theorem entry_one (i j : ℤ) : entry (1 : Op k) i j = if j = i then 1 else 0 :=
  Finsupp.single_apply

theorem op_ext (h : ∀ j, a (vec k j) = b (vec k j)) : a = b :=
  (Finsupp.basisSingleOne : Basis ℤ k (V k)).ext h

theorem entry_ext (h : ∀ i j, entry a i j = entry b i j) : a = b :=
  op_ext fun j => Finsupp.ext fun i => h i j

theorem entry_sum {ι : Type*} (t : Finset ι) (f : ι → Op k) (i j : ℤ) :
    entry (∑ x ∈ t, f x) i j = ∑ x ∈ t, entry (f x) i j := by
  simp [entry, LinearMap.sum_apply, Finsupp.finsetSum_apply]

theorem entry_mul (a b : Op k) (i j : ℤ) :
    entry (a*b) i j = ∑ l ∈ (b (vec k j)).support, entry a i l * entry b l j := by
  have ha : a = Finsupp.linearCombination k (fun l => a (vec k l)) := by
    apply op_ext
    intro l
    rw [vec, Finsupp.linearCombination_single, one_smul]
    rfl
  change a (b (vec k j)) i = _
  conv_lhs => rw [ha]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, entry, mul_comm]

theorem mul_eq_sum (a b : Op k) (i j : ℤ) (t : Finset ℤ)
    (ht : ∀ l, l ∉ t → entry a i l * entry b l j = 0) :
    entry (a*b) i j = ∑ l ∈ t, entry a i l * entry b l j := by
  rw [entry_mul]
  apply Finset.sum_congr_of_eq_on_inter
  · exact fun l _ hl => ht l hl
  · intro l _ hl
    rw [show entry b l j = 0 from Finsupp.notMem_support_iff.mp hl, mul_zero]
  · intro l _ _; rfl

def Window (w : Word) (r : ℕ) (i j : ℤ) : Prop :=
  ∀ t : ℤ, t.natAbs ≤ r → w (i+t) = w (j+t)

structure IsLocal (w : Word) (r : ℕ) (a : Op k) : Prop where
  band : ∀ i j : ℤ, r < (i-j).natAbs → entry a i j = 0
  same : ∀ i j i' j' : ℤ, i-j = i'-j' → Window w r i i' → entry a i j = entry a i' j'

theorem IsLocal.mono (ha : IsLocal w r a) (h : r ≤ s) : IsLocal w s a where
  band i j h' := ha.band i j (lt_of_le_of_lt h h')
  same i j i' j' he hw := ha.same i j i' j' he fun t ht => hw t (ht.trans h)

def space (k : Type*) [Field k] (w : Word) (r : ℕ) : Submodule k (Op k) where
  carrier := {a | IsLocal w r a}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb
    constructor
    · intro i j h
      rw [entry_add, ha.band i j h, hb.band i j h, add_zero]
    · intro i j u v h hw
      rw [entry_add, entry_add, ha.same i j u v h hw, hb.same i j u v h hw]
  smul_mem' := by
    intro c a ha
    constructor
    · intro i j h
      rw [entry_smul, ha.band i j h, mul_zero]
    · intro i j u v h hw
      rw [entry_smul, entry_smul, ha.same i j u v h hw]

def offsets (r : ℕ) := Finset.Icc (-(r : ℤ)) (r : ℤ)

theorem mem_offsets {t : ℤ} : t ∈ offsets r ↔ t.natAbs ≤ r := by
  simp only [offsets, Finset.mem_Icc]
  omega

theorem IsLocal.product (ha : IsLocal w r a) (b : Op k) (i j : ℤ) :
    entry (a*b) i j = ∑ t ∈ offsets r, entry a i (i+t) * entry b (i+t) j := by
  rw [mul_eq_sum a b i j ((offsets r).image (i + ·)), Finset.sum_image]
  · exact Set.injOn_of_injective (add_right_injective i)
  · intro l hl
    rw [ha.band, zero_mul]
    by_contra! he
    exact hl (Finset.mem_image.mpr ⟨l-i, mem_offsets.mpr (by omega), by omega⟩)

theorem IsLocal.mul (ha : IsLocal w r a) (hb : IsLocal w s b) :
    IsLocal w (r+s) (a*b) where
  band i j h := by
    rw [ha.product]
    apply Finset.sum_eq_zero
    intro t ht
    have := mem_offsets.mp ht
    rw [hb.band _ _ (by omega), mul_zero]
  same i j u v he hw := by
    rw [ha.product, ha.product]
    apply Finset.sum_congr rfl
    intro t ht
    have := mem_offsets.mp ht
    rw [ha.same i (i+t) u (u+t) (by omega) (fun x hx => hw x (by omega)),
      hb.same (i+t) j (u+t) v (by omega) ?_]
    intro x hx
    rw [add_assoc, add_assoc]
    exact hw _ (by omega)


def shift (k : Type*) [Field k] (d : ℤ) : Op k :=
  Finsupp.linearCombination k (fun j => vec k (j+d))

def diag (f : ℤ → k) : Op k :=
  Finsupp.linearCombination k (fun j => f j • vec k j)

@[simp] theorem shift_vec (d j : ℤ) : shift k d (vec k j) = vec k (j+d) := by
  simp [shift, vec]

@[simp] theorem diag_vec (f : ℤ → k) (j : ℤ) : diag f (vec k j) = f j • vec k j := by
  simp [diag, vec]

@[simp] theorem entry_shift (d i j : ℤ) :
    entry (shift k d) i j = if j+d = i then 1 else 0 := by
  rw [entry, shift_vec]
  exact Finsupp.single_apply

@[simp] theorem entry_diag (f : ℤ → k) (i j : ℤ) :
    entry (diag f) i j = if j = i then f j else 0 := by
  rw [entry, diag_vec, Finsupp.smul_apply, smul_eq_mul, vec, Finsupp.single_apply]
  split <;> simp

theorem entry_mul_shift (d i j : ℤ) : entry (a * shift k d) i j = entry a i (j+d) := by
  simp [entry]

theorem entry_shift_mul (d i j : ℤ) : entry (shift k d * a) i j = entry a (i-d) j := by
  rw [mul_eq_sum _ _ _ _ {i-d}, Finset.sum_singleton, entry_shift, sub_add_cancel]
  · simp
  · intro l hl
    rw [entry_shift, ite_eq_right (by simp at hl; omega), zero_mul]

theorem entry_mul_diag (f : ℤ → k) (i j : ℤ) :
    entry (a * diag f) i j = entry a i j * f j := by
  simp [entry, mul_comm]

theorem entry_diag_mul (f : ℤ → k) (i j : ℤ) :
    entry (diag f * a) i j = f i * entry a i j := by
  rw [mul_eq_sum _ _ _ _ {i}, Finset.sum_singleton, entry_diag, ite_eq_left rfl]
  intro l hl
  rw [entry_diag, ite_eq_right (by simpa using hl), zero_mul]

theorem shift_mul (d e : ℤ) : shift k d * shift k e = shift k (e+d) := by
  apply op_ext
  intro j
  simp [add_assoc]

theorem shift_zero : shift k 0 = 1 := by
  apply op_ext
  intro j
  simp

theorem shift_local (d : ℤ) : IsLocal w d.natAbs (shift k d) where
  band i j h := by rw [entry_shift, ite_eq_right (by omega)]
  same i j u v h _ := by simp only [entry_shift]; split_ifs <;> first | rfl | omega

theorem one_local : IsLocal w r (1 : Op k) := by
  rw [← shift_zero]
  exact (shift_local _).mono (by simp)

def color (k : Type*) [Field k] (w : Word) (b : Bool) : Op k :=
  diag (fun i => if w i = b then 1 else 0)

theorem color_local (c : Bool) : IsLocal w 0 (color k w c) where
  band i j h := by rw [color, entry_diag, ite_eq_right (by omega)]
  same i j u v h hw := by
    rw [color, entry_diag, entry_diag]
    by_cases he : j = i
    · subst j
      obtain rfl : v = u := by omega
      simpa using congrArg (fun z => if z = c then (1 : k) else 0) (hw 0 (by simp))
    · rw [ite_eq_right he, ite_eq_right (by omega)]

def generators (k : Type*) [Field k] (w : Word) : Set (Op k) :=
  {1, shift k 1, shift k (-1), color k w false, color k w true}

def ringOf (k : Type*) [Field k] (w : Word) : Subalgebra k (Op k) :=
  Algebra.adjoin k (generators k w)

theorem gen_local {a : Op k} (h : a ∈ generators k w) : IsLocal w 1 a := by
  rcases h with rfl | rfl | rfl | rfl | h
  · exact one_local
  · exact shift_local 1
  · exact shift_local (k := k) (w := w) (-1)
  · exact (color_local _).mono (by decide)
  · rw [Set.mem_singleton_iff.mp h]
    exact (color_local _).mono (by decide)

theorem local_of_mem (h : a ∈ ringOf k w) : ∃ r, IsLocal w r a := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, gen_local ha⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨0, (space k w 0).smul_mem c one_local⟩
  | add a b _ _ ha hb =>
    obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hb
    exact ⟨max r s, (space k w _).add_mem (hr.mono (le_max_left _ _))
      (hs.mono (le_max_right _ _))⟩
  | mul a b _ _ ha hb =>
    obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hb
    exact ⟨r+s, hr.mul hs⟩



theorem shift_mem (d : ℤ) : shift k d ∈ ringOf k w := by
  have hp : shift k 1 ∈ ringOf k w := Algebra.subset_adjoin (by simp [generators])
  have hm : shift k (-1) ∈ ringOf k w := Algebra.subset_adjoin (by simp [generators])
  induction d using Int.induction_on with
  | zero => rw [shift_zero]; exact one_mem _
  | succ n ih => rw [← shift_mul]; exact mul_mem hp ih
  | pred n ih => rw [sub_eq_add_neg, ← shift_mul]; exact mul_mem hm ih

theorem color_mem (c : Bool) : color k w c ∈ ringOf k w :=
  Algebra.subset_adjoin (by cases c <;> simp [generators])

def translate (d : ℤ) (a : Op k) := shift k (-d) * a * shift k d

theorem translate_mem (d : ℤ) (ha : a ∈ ringOf k w) : translate d a ∈ ringOf k w :=
  mul_mem (mul_mem (shift_mem _) ha) (shift_mem _)

theorem diag_translate (d : ℤ) (f : ℤ → k) :
    translate d (diag f) = diag (fun j => f (j+d)) := by
  apply op_ext
  intro j
  simp [translate]

theorem diag_mul (f g : ℤ → k) : diag f * diag g = diag (fun j => f j * g j) := by
  apply op_ext
  intro j
  simp [smul_smul, mul_comm]

open Classical in
def proj (k : Type*) [Field k] (P : ℤ → Prop) : Op k :=
  diag (fun i => if P i then 1 else 0)

theorem proj_true : proj k (fun _ => True) = 1 := by
  apply op_ext
  intro j
  simp [proj]

theorem proj_and (P Q : ℤ → Prop) :
    proj k P * proj k Q = proj k (fun j => P j ∧ Q j) := by
  rw [proj, proj, diag_mul, proj]
  congr 1
  funext j
  split_ifs <;> simp_all

theorem proj_translate (P : ℤ → Prop) (d : ℤ) :
    translate d (proj k P) = proj k (fun i => P (i+d)) := by
  simp [proj, diag_translate]

theorem proj_mem (i : ℤ) (t : Finset ℤ) :
    proj k (fun j => ∀ x ∈ t, w (j+x) = w (i+x)) ∈ ringOf k w := by
  induction t using Finset.induction_on with
  | empty => simp [proj_true, one_mem]
  | @insert d t _ ih =>
    simp only [Finset.forall_mem_insert]
    rw [← proj_and (fun j => w (j+d) = w (i+d)), ← proj_translate (fun j => w j = w (i+d))]
    apply mul_mem _ ih
    apply translate_mem
    convert (color_mem (k := k) (w := w) (w (i+d))) using 1
    unfold proj color
    congr 1
    funext j
    split_ifs <;> rfl

theorem window_mem (i : ℤ) (r : ℕ) :
    proj k (fun j => Window w r j i) ∈ ringOf k w := by
  simpa only [mem_offsets, Window] using proj_mem (k := k) (w := w) i (offsets r)


end
end ExtensiveAmenability.Local
