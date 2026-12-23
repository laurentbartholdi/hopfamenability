/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.LocalBounds
public import ExtensiveAmenability.LowerGrowth

/-! # Quadratic growth of the linear-complexity model -/

@[expose] public section

namespace ExtensiveAmenability.MatrixLie
noncomputable section

open Module Words Local Filter
universe u
variable (k : Type u) [Field k]

theorem lift_space {L Q : Type u} [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
    (f : L →ₗ⁅k⁆ Q) (hf : Function.Surjective f)
    (E : Submodule k Q) [FiniteDimensional k E] :
    ∃ D : Submodule k L, FiniteDimensional k D ∧ D.map f.toLinearMap = E := by
  obtain ⟨g,hg⟩ := f.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  exact ⟨E.map g, by infer_instance, by rw [← Submodule.map_comp, hg, Submodule.map_id]⟩

variable (w : Word)
local notation "A" => ringOf k w
set_option backward.isDefEq.respectTransparency true

theorem contained (D : Submodule k (sl k A)) [FiniteDimensional k D] :
    ∃ r : ℕ, D ≤ region k w r := by
  classical
  obtain ⟨t,ht⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite k D)
  obtain ⟨r,hr⟩ := uniform (t.image Subtype.val)
  refine ⟨r, ?_⟩
  rw [← ht]
  exact Submodule.span_le.mpr fun x hx => hr x.val (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

theorem ball_region {D : Submodule k (sl k A)} {r : ℕ} (h : D ≤ region k w r)
    (n : ℕ) : lieBall k D n ≤ region k w ((n+1)*r) := by
  induction n with
  | zero => simpa [lieBall] using h
  | succ n ih =>
    rw [lieBall]
    apply sup_le
    · intro x hx p q
      exact (ih hx p q).mono (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · apply Submodule.map₂_le.mpr
      intro x hx y hy
      rw [Nat.succ_mul, add_comm (_ * r)]
      exact LocalMat.lie (h hx) (ih hy)

theorem upper (E : Submodule k (model k w)) [FiniteDimensional k E] :
    ∃ r : ℕ, ∀ n, let d := 2*((n+1)*r)+1
                  finrank k (lieBall k E n) ≤ 25 * (d * complexity w d) := by
  obtain ⟨D,hD,rfl⟩ := lift_space k (π k A) (onto k A) E
  obtain ⟨r,hr⟩ := contained k w D
  refine ⟨r, fun n => ?_⟩
  let : FiniteDimensional k (region k w ((n+1)*r)) :=
    FiniteDimensional.of_injective _ (read_inj (k := k) (w := w) (r := (n+1)*r))
  let : FiniteDimensional k (lieBall k D n) := by
    rw [Hierarchy.ball_eq]
    exact HopfAmenability.finiteDimensional_lieGrowthBall k D _
  rw [← Hierarchy.map_ball]
  exact (Submodule.finrank_map_le _ _).trans
    ((Submodule.finrank_mono (ball_region k w hr n)).trans (dim_region _ _ _))

theorem quadratic (q : ℚ) (hq : 1 < q) :
    ∃ C : ℚ, ∀ n : ℕ, ((n:ℚ)+1)^2 ≤ C * q^n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < q by exact_mod_cast hq)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨max (((N:ℚ)+1)^2) q, fun n => ?_⟩
  by_cases hn : n+1 ≥ N
  · have he := hN (n+1) hn
    have ht : ((↑(n+1) : ℝ)^2) ≤ (q:ℝ)^(n+1) :=
      (div_le_one (by positivity)).mp (le_of_lt he)
    have hq' : ((n:ℚ)+1)^2 ≤ q^(n+1) := by exact_mod_cast ht
    rw [pow_succ' q n] at hq'
    exact hq'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · calc
      _ ≤ ((N:ℚ)+1)^2 := by gcongr; omega
      _ ≤ _ := (le_max_left _ _).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq.le))

theorem linear_subexp : SubexponentialGrowth k (model k linear) := by
  intro E hE q hq
  obtain ⟨r,hr⟩ := upper k linear E
  obtain ⟨C,hC⟩ := quadratic q hq
  refine ⟨100 * (2*(r:ℚ)+1)^2 * C, fun n => ?_⟩
  let d := 2*((n+1)*r)+1
  have he : finrank k (lieBall k E n) ≤ 100 * (2*r+1)^2 * (n+1)^2 := by
    calc
      _ ≤ 25 * (d * complexity linear d) := hr n
      _ ≤ 25 * (d * (4*d)) := by gcongr; exact linear_bound d (by unfold d; omega)
      _ = 100 * d^2 := by ring
      _ ≤ 100 * ((2*r+1)*(n+1))^2 := by gcongr; unfold d; nlinarith
      _ = _ := by ring
  apply (Nat.cast_le (α := ℚ)).mpr he |>.trans
  push_cast
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left (hC n) (by positivity)

end
end ExtensiveAmenability.MatrixLie
