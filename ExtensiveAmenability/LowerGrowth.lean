/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.MatrixGenerators
public import ExtensiveAmenability.Hierarchy
public import ExtensiveAmenability.Words

/-! # Lower growth bounds from distinct word patterns -/

@[expose] public section

namespace ExtensiveAmenability.MatrixLie
noncomputable section

open Words Local Module HopfAmenability

universe u
variable (k : Type u) [Field k] (w : Word)
local notation "A" => ringOf k w

def patternOp (i : ℤ) : ℕ → A
  | 0 => 1
  | n+1 => ⟨color k w (w i), color_mem _⟩ *
      (⟨shift k (-1), shift_mem _⟩ * patternOp (i+1) n)

theorem patternOp_ball (i : ℤ) (n : ℕ) (p q : Idx) (h : p ≠ q) :
    root k h (patternOp k w i n) ∈ lieBall k (F k w) (2*n) := by
  induction n generalizing i p q with
  | zero =>
    rw [mul_zero, lieBall, patternOp]
    apply gen_mem
    change (1 : Op k) ∈ generators k w
    simp [generators]
  | succ n ih =>
    rw [patternOp, show 2*(n+1) = 2*n+1+1 by omega]
    apply mul_ball
    · change color k w (w i) ∈ generators k w
      cases w i <;> simp [generators]
    intro a b hab
    apply mul_ball
    · change shift k (-1) ∈ generators k w
      simp [generators]
    exact ih (i+1)

theorem block_succ (i j : ℤ) (n : ℕ) :
    block w (n+1) i = block w (n+1) j ↔
      w i = w j ∧ block w n (i+1) = block w n (j+1) := by
  have he (a : ℤ) (t : Fin n) : block w (n+1) a t.succ = block w n (a+1) t := by
    unfold block
    congr 1
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    omega
  constructor
  · intro h
    exact ⟨by simpa [block] using congrFun h 0,
      funext fun t => by rw [← he, ← he, h]⟩
  · rintro ⟨h,h'⟩
    funext t
    refine Fin.cases ?_ (fun x => ?_) t
    · simpa [block] using h
    · rw [he, he, h']

theorem patternOp_entry (i j : ℤ) (n : ℕ) :
    entry (patternOp k w i n).val j (j+n) = if block w n j = block w n i then 1 else 0 := by
  induction n generalizing i j with
  | zero => simp [patternOp, Subsingleton.elim (block w 0 j) (block w 0 i)]
  | succ n ih =>
    change entry (color k w (w i) * (shift k (-1) * (patternOp k w (i+1) n).val)) _ _ = _
    rw [color, entry_diag_mul, entry_shift_mul, sub_neg_eq_add,
      show j + ↑(n+1) = j+1+n by push_cast; omega, ih]
    simp only [block_succ]
    split_ifs <;> simp_all

def pick {n : ℕ} (v : Patterns w n) := v.property.choose

theorem picked {n : ℕ} (v : Patterns w n) : block w n (pick w v) = v.val :=
  v.property.choose_spec

def coeffAt (i j : ℤ) : A →ₗ[k] k where
  toFun a := entry a.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem independent (n : ℕ) :
    LinearIndependent k (fun v : Patterns w n => patternOp k w (pick w v) n) := by
  classical
  apply linearIndependent_iff'.mpr
  intro t g he v hv
  have h := congrArg (coeffAt k w (pick w v) (pick w v+n)) he
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem v hv] at h
  · rw [map_smul] at h
    change g v * entry _ _ _ = 0 at h
    simpa [patternOp_entry] using h
  · intro u _ hu
    rw [map_smul]
    change g u * entry _ _ _ = 0
    rw [patternOp_entry, picked, picked, ite_eq_right (fun e => hu (Subtype.ext e.symm)), mul_zero]

theorem lower (n m : ℕ) (hm : 2 * n ≤ m) :
    complexity w n ≤ finrank k (lieBall k (F k w) m) := by
  classical
  let F' := F k w
  let B := lieBall k F' m
  let : FiniteDimensional k F' := finite_F k w
  let : FiniteDimensional k B := by
    unfold B
    rw [Hierarchy.ball_eq]
    exact finiteDimensional_lieGrowthBall k F' _
  have h : lieBall k F' (2*n) ≤ B := by
    unfold B
    rw [Hierarchy.ball_eq, Hierarchy.ball_eq]
    exact lieGrowthBall_mono k F' hm
  let h01 : (0 : Idx) ≠ 1 := by decide
  let v : Patterns w n → B := fun x =>
    ⟨_, h (patternOp_ball k w (pick w x) n 0 1 h01)⟩
  have hv : LinearIndependent k v := by
    apply LinearIndependent.of_comp B.subtype
    exact (independent k w n).map' (root k h01) (LinearMap.ker_eq_bot.mpr (root_injective k h01))
  exact hv.fintype_card_le_finrank


theorem model_exp : FinitelyGeneratedExponentialGrowth k (model k exponential) := by
  refine ⟨F k exponential, finite_F k _, generates_F k _, 17/16, by norm_num, 8,
    fun m hm => ?_⟩
  let n := m / 2
  have h : 2 ^ n ≤ finrank k (lieBall k (F k exponential) m) ^ 4 :=
    (exponential_bound n (by unfold n; omega)).trans
      (Nat.pow_le_pow_left (lower k exponential n m (by unfold n; omega)) _)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [← pow_mul]
  calc
    _ ≤ (17/16 : ℚ) ^ (9*n) :=
      pow_le_pow_right₀ (by norm_num) (by unfold n; omega)
    _ ≤ (2 : ℚ)^n := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by exact_mod_cast h

theorem infinite_model : ¬FiniteDimensional k (model k w) := by
  intro h
  let h01 : (0 : Idx) ≠ 1 := by decide
  let x : ℕ → A := fun n => ⟨shift k n, shift_mem _⟩
  have hx : LinearIndependent k x := by
    apply linearIndependent_iff'.mpr
    intro s g he i hi
    have e := congrArg (coeffAt k w i 0) he
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at e
    · rw [map_smul] at e
      change g i * entry (shift k i) i 0 = 0 at e
      simpa using e
    · intro j _ hj
      rw [map_smul]
      change g j * entry (shift k j) i 0 = 0
      simp [hj]
  have hy := hx.map' (root k h01) (LinearMap.ker_eq_bot.mpr (root_injective k h01))
  let := hy.finite
  exact not_finite ℕ


end
end ExtensiveAmenability.MatrixLie
