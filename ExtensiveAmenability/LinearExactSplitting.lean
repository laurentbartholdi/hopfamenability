/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Vector-space splittings of short exact sequences

The section is linear over the ground field only; there is no assertion
that it intertwines any additional algebra action.
-/

@[expose] public section

namespace HopfAmenability

variable {k M N P : Type*} [Field k]
variable [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
variable [AddCommGroup P] [Module k P]

/-- Every short exact sequence of vector spaces has a normal form with
the prescribed inclusion. No equivariant splitting is required. -/
theorem exists_linearEquiv_of_shortExact
    (i : M →ₗ[k] N) (p : N →ₗ[k] P) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hexact : LinearMap.range i = LinearMap.ker p) :
    ∃ s : P →ₗ[k] N, p.comp s = LinearMap.id ∧
      ∃ e : (P × M) ≃ₗ[k] N, ∀ q m, e (q, m) = s q + i m := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hps (q : P) : p (s q) = q := LinearMap.congr_fun hs q
  have hpi (m : M) : p (i m) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← hexact]
    exact LinearMap.mem_range_self i m
  have hinj : Function.Injective (s.coprod i) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨q, m⟩ h
    have hsum : s q + i m = 0 := h
    have hq : q = 0 := by
      have := congrArg p hsum
      simpa only [map_add, hps, hpi, add_zero, map_zero] using this
    have hm : m = 0 := hi (by simpa only [hq, map_zero, zero_add] using hsum)
    simp [hq, hm]
  have hsurj : Function.Surjective (s.coprod i) := by
    intro n
    have hker : n - s (p n) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, hps, sub_self]
    rw [← hexact] at hker
    obtain ⟨m, hm⟩ := hker
    refine ⟨(p n, m), ?_⟩
    change s (p n) + i m = n
    rw [hm]
    abel
  exact ⟨s, hs, LinearEquiv.ofBijective (s.coprod i) ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

end HopfAmenability
