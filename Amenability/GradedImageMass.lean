/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertMass

/-! # Preservation of Hilbert mass under maps injective on the test subspace -/

namespace GradedHilbert

noncomputable section

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
variable (H : ℕ → Submodule k W) [DirectSum.Decomposition H]
variable [∀ n, FiniteDimensional k (G n)]

theorem componentMass_map_of_injOn (f : V →ₗ[k] W) (hf : PreservesComponents G H f)
    {S : Submodule k V} (hS : S.IsHomogeneous G) (hinj : Set.InjOn f S) :
    componentMass H (S.map f) = componentMass G S := by
  have hker : S ⊓ f.ker = ⊥ := by
    apply bot_unique
    intro x hx
    apply (Submodule.mem_bot k).mpr
    apply hinj hx.1 S.zero_mem
    exact hx.2.trans f.map_zero.symm
  have h := componentMass_map_add_ker G H f hf hS
  simpa only [hker, componentMass_bot, add_zero] using h

end

end GradedHilbert
