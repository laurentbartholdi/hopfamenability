/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.WordBasics

/-! # A Toeplitz word of exponential complexity -/

@[expose] public section

namespace ExtensiveAmenability.Words
noncomputable section

/-- Retain a certified subset of the holes, with a strict majority in one period. -/
structure Stage where
  p : ℕ
  pos : 0 < p
  value : ℤ → Option Bool
  periodic : ∀ i m : ℤ, value (i + m*p) = value i
  holes : Finset ℕ
  bound : ∀ o ∈ holes, o < p
  empty : ∀ o ∈ holes, value o = none
  dense : p < 2 * holes.card

namespace Stage

def start : Stage where
  p := 1
  pos := by decide
  value := fun _ => none
  periodic := fun _ _ => rfl
  holes := {0}
  bound := by simp
  empty := by simp
  dense := by simp

variable (s : Stage)

def codes := 2 ^ s.holes.card
def copies := (s.codes + 1) * (s.p + 1)
def count := s.codes + s.copies + 1

theorem codes_pos : 0 < s.codes := by unfold codes; positivity

theorem grow : s.p < s.count * s.p := by
  have := s.codes_pos
  exact lt_mul_of_one_lt_left s.pos (by unfold count; omega)

def enum : Fin s.codes ≃ (↥s.holes → Bool) :=
  Fintype.equivOfCardEq (by simp [codes])

def fill (j o : ℕ) : Option Bool :=
  if hj : j < s.codes then
    some (if ho : o ∈ s.holes then s.enum ⟨j,hj⟩ ⟨o,ho⟩ else false)
  else if j = s.codes + s.copies then some false else none

def paint (i : ℤ) : Option Bool :=
  let r := (i % ↑(s.count * s.p)).toNat
  (s.value i).or (s.fill (r / s.p) (r % s.p))

theorem period (i m : ℤ) : s.paint (i + m * ↑(s.count * s.p)) = s.paint i := by
  unfold paint
  rw [Int.add_mul_emod_self_right, Nat.cast_mul, ← mul_assoc, s.periodic]

theorem index_lt {j o : ℕ} (hj : j < s.count) (ho : o < s.p) :
    j * s.p + o < s.count * s.p :=
  calc
    _ < (j+1) * s.p := by rw [add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hj

theorem paint_at {j o : ℕ} (hj : j < s.count) (ho : o < s.p) :
    s.paint (↑(j*s.p+o)) = (s.value o).or (s.fill j o) := by
  have hr : (↑(j*s.p+o) : ℤ) % ↑(s.count*s.p) = ↑(j*s.p+o) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast s.index_lt hj ho)
  have he : s.value ↑(j*s.p+o) = s.value o := by
    rw [Nat.cast_add, Nat.cast_mul, add_comm, s.periodic]
  simp only [paint]
  rw [hr, Int.toNat_natCast, he, add_comm (j*s.p), Nat.add_mul_div_right _ _ s.pos,
    Nat.div_eq_of_lt ho, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]

def remaining := ((Finset.range s.copies) ×ˢ s.holes).image
  (fun t => (s.codes+t.1)*s.p+t.2)

theorem card_remaining : s.remaining.card = s.copies * s.holes.card := by
  unfold remaining
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨i,o⟩ hi ⟨j,u⟩ hj he
  have ho := s.bound o (Finset.mem_product.mp hi).2
  have hu := s.bound u (Finset.mem_product.mp hj).2
  dsimp at he
  have hx := congrArg (· % s.p) he
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hu] at hx
  subst u
  exact Prod.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right s.pos
    (Nat.add_right_cancel he))) rfl

theorem majority : s.count * s.p < 2 * s.remaining.card := by
  rw [card_remaining, mul_left_comm]
  have h := Nat.mul_le_mul_left s.copies s.dense
  unfold count copies at *
  nlinarith



def next : Stage where
  p := s.count * s.p
  pos := lt_trans s.pos s.grow
  value := s.paint
  periodic := s.period
  holes := s.remaining
  bound := by
    intro n hn
    obtain ⟨⟨i,o⟩,ht,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hi,ho⟩ := Finset.mem_product.mp ht
    exact s.index_lt (by simp [count]; have := Finset.mem_range.mp hi; omega) (s.bound _ ho)
  empty := by
    intro n hn
    obtain ⟨⟨i,o⟩,ht,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hi,ho⟩ := Finset.mem_product.mp ht
    have h : i < s.copies := Finset.mem_range.mp hi
    change s.paint ↑((s.codes+i)*s.p+o) = none
    rw [paint_at _ (by unfold count; omega) (s.bound o ho), s.empty o ho]
    simp [fill, Nat.ne_of_lt h]
  dense := s.majority

theorem stays {i : ℤ} {b : Bool} (he : s.value i = some b) :
    s.next.value i = some b := by
  change s.paint i = _
  simp [paint, he]

theorem filled {i : ℤ} (hi : i.natAbs < s.p) : ∃ b, s.next.value i = some b := by
  change ∃ b, s.paint i = some b
  by_cases h : 0 ≤ i
  · have he : i = ↑(0*s.p+i.toNat) := by simp; omega
    rw [he, s.paint_at (by unfold count; omega) (by omega)]
    cases s.value i.toNat <;> simp [fill, s.codes_pos]
  · let o := (i + s.p).toNat
    have ho : o < s.p := by unfold o; omega
    have he : i + 1 * ↑(s.count*s.p) = ↑((s.codes+s.copies)*s.p+o) := by
      unfold count o
      rw [add_mul, one_mul]
      push_cast
      omega
    rw [← s.period i 1, he, s.paint_at (by unfold count; omega) ho]
    cases s.value o <;> simp [fill]

theorem pattern (j : Fin s.codes) (o : ↥s.holes) :
    s.next.value (↑(j.val*s.p) + (o.val : ℤ)) = some (s.enum j o) := by
  change s.paint _ = _
  rw [← Nat.cast_add, paint_at _ (by unfold count; omega) (s.bound _ o.property),
    s.empty _ o.property]
  simp [fill, j.isLt, o.property]

end Stage

def stage : ℕ → Stage
  | 0 => Stage.start
  | n+1 => (stage n).next

theorem growing (n : ℕ) : n < (stage n).p := by
  induction n with
  | zero => exact (stage 0).pos
  | succ n ih => exact lt_of_le_of_lt ih (stage n).grow

theorem stable {i : ℤ} {b : Bool} {n m : ℕ} (hn : n ≤ m)
    (h : (stage n).value i = some b) : (stage m).value i = some b := by
  induction hn with
  | refl => exact h
  | step _ ih => exact Stage.stays _ ih

def exponential : Word := fun i => ((stage (i.natAbs+1)).value i).getD false

theorem fixed {i : ℤ} {b : Bool} {n : ℕ} (h : (stage n).value i = some b) :
    exponential i = b := by
  obtain ⟨a,ha⟩ := (stage i.natAbs).filled (i := i) (growing _)
  change (stage (i.natAbs+1)).value i = some a at ha
  have he := (stable (le_max_left _ n) ha).symm.trans (stable (le_max_right _ n) h)
  simp [exponential, ha, Option.some.inj he]

theorem exponential_toeplitz : Toeplitz exponential := by
  intro i
  obtain ⟨a,ha⟩ := (stage i.natAbs).filled (i := i) (growing _)
  let s := stage (i.natAbs+1)
  change s.value i = some a at ha
  exact ⟨s.p, s.pos, fun m => (fixed (n := i.natAbs+1)
    ((s.periodic i m).trans ha)).trans (fixed (n := i.natAbs+1) ha).symm⟩

theorem many (n : ℕ) : (stage n).codes ≤ complexity exponential (stage n).p := by
  classical
  let s := stage n
  let f := fun j : Fin s.codes => atPos exponential s.p ↑(j.val*s.p)
  rw [← Fintype.card_fin (stage n).codes]
  apply Fintype.card_le_of_injective f
  intro j k h
  apply s.enum.injective
  funext o
  have he := congrFun (congrArg Subtype.val h) (⟨o.val,s.bound _ o.property⟩ : Fin s.p)
  exact (fixed (n := n+1) (s.pattern j o)).symm.trans
    (he.trans (fixed (n := n+1) (s.pattern k o)))



theorem exponential_bound (n : ℕ) (hn : 0 < n) : 2^n ≤ complexity exponential n ^ 4 := by
  let s := stage n
  let t := s.p / n + 1
  have hp : n < s.p := growing n
  have h1 : s.p ≤ n*t := by
    unfold t
    rw [mul_add, mul_one]
    have := Nat.div_add_mod s.p n
    have := Nat.mod_lt s.p hn
    omega
  have h2 : n*t ≤ 4*s.holes.card := by
    unfold t
    rw [mul_add, mul_one]
    have := Nat.mul_div_le s.p n
    have := s.dense
    omega
  have h3 : (2 : ℕ)^s.holes.card ≤ complexity exponential n ^ t :=
    (many n).trans (chunks exponential hn h1)
  apply le_of_pow_le_pow_left₀ (n := t) (Nat.succ_ne_zero _) (by positivity)
  rw [← pow_mul, ← pow_mul, mul_comm 4 t, pow_mul (complexity exponential n)]
  calc
    _ ≤ (2 : ℕ)^(4*s.holes.card) := Nat.pow_le_pow_right (by decide) h2
    _ = (2^s.holes.card)^4 := by rw [← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left h3 4

theorem exponential_aperiodic : Aperiodic exponential :=
  aperiodic_of_exp exponential_bound


end
end ExtensiveAmenability.Words
