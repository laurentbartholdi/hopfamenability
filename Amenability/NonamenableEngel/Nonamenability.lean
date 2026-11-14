/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Expansion
import Amenability.LieGeneratorTest

/-! # Nonamenability in the project's existing ordinary UEA and Lie predicates -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

theorem constructed_uea_not_algebraicallyAmenable :
    ¬ HasActionFolnerSubspaces (k := ℚ)
      (H := ConstructedEnveloping) (M := ConstructedEnveloping) := by
  intro h
  obtain ⟨W, hW, hWfin, hbound⟩ := h generatorSpace inferInstance (1 / 4) (by norm_num)
  have := hWfin
  have : FiniteDimensional ℚ (actionExpansion generatorSpace W) := by
    unfold actionExpansion
    infer_instance
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  have hpos : (0 : ℚ) < sfinrank ℚ W := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := W)
  have hexpand : (3 : ℚ) * sfinrank ℚ W ≤
      2 * sfinrank ℚ (actionSubspace generatorSpace W) := by
    exact_mod_cast constructed_expansion W
  have hmono : (sfinrank ℚ (actionSubspace generatorSpace W) : ℚ) ≤
      sfinrank ℚ (actionExpansion generatorSpace W) := by
    exact_mod_cast (Submodule.finrank_mono
      (show actionSubspace generatorSpace W ≤ actionExpansion generatorSpace W from le_sup_right))
  norm_num at hbound
  linarith

theorem constructed_not_algebraicallyAmenable :
    ¬ IsAlgebraicallyAmenableLieAlgebra (k := ℚ) (L := ConstructedLie) :=
  constructed_uea_not_algebraicallyAmenable

theorem constructed_not_amenable : ¬ IsAmenableLieAlgebra (k := ℚ) (L := ConstructedLie) := by
  intro h
  exact constructed_not_algebraicallyAmenable h.isAlgebraicallyAmenable

end

end HopfAmenability.NonamenableEngel
