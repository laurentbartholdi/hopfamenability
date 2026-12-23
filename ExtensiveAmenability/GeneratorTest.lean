/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Defs
public import Amenability.SubexponentialGrowth
public import Mathlib.Tactic.Positivity

/-! # Testing the Følner condition on generators -/

@[expose] public section

open Module Submodule

namespace ExtensiveAmenability

variable {k V A : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {G : Set (Module.End k V)}

namespace GeneratorTest

/-- A finite list of tests suffices to bound the extra dimensions needed by P. -/
def Controlled (G : Set (Module.End k V)) (P : Submodule k V → Submodule k V) : Prop :=
  ∃ S : Finset (Module.End k V), ↑S ⊆ G ∧ ∃ c : ℕ,
    ∀ E W : Submodule k V, FiniteDimensional k W →
      (∀ f ∈ S, E.map f ≤ E ⊔ W) →
      ∃ B : Submodule k V, FiniteDimensional k B ∧ finrank k B ≤ c * finrank k W ∧
        P E ≤ E ⊔ B

variable {P Q R : Submodule k V → Submodule k V}

theorem trivial_bound (h : ∀ E, P E ≤ E) : Controlled G P := by
  refine ⟨∅, by simp, 0, fun E _ _ _ => ⟨⊥, inferInstance, by simp, ?_⟩⟩
  exact (h E).trans le_sup_left

theorem combine (hp : Controlled G P) (hq : Controlled G Q) (f : Module.End k V)
    (h : ∀ E B D : Submodule k V, P E ≤ E ⊔ B → Q E ≤ E ⊔ D →
      R E ≤ E ⊔ (B ⊔ D.map f)) : Controlled G R := by
  classical
  obtain ⟨S, hs, a, ha⟩ := hp
  obtain ⟨T, ht, b, hb⟩ := hq
  refine ⟨S ∪ T, by simpa using Set.union_subset hs ht, a+b, ?_⟩
  intro E W hw hW
  obtain ⟨B, hB, h1, h2⟩ := ha E W hw (fun g hg => hW g (Finset.mem_union_left _ hg))
  obtain ⟨D, hD, h3, h4⟩ := hb E W hw (fun g hg => hW g (Finset.mem_union_right _ hg))
  refine ⟨B ⊔ D.map f, inferInstance, ?_, h E B D h2 h4⟩
  rw [add_mul]
  have := Submodule.finrank_sup_add_finrank_inf_eq B (D.map f)
  have := Submodule.finrank_map_le f D
  omega

theorem sup_bound (hp : Controlled G P) (hq : Controlled G Q)
    (h : ∀ E, R E ≤ P E ⊔ Q E) : Controlled G R := by
  apply combine hp hq LinearMap.id
  intro E B D hB hD
  rw [Submodule.map_id]
  exact (h E).trans (sup_le (hB.trans (sup_le_sup_left le_sup_left _))
    (hD.trans (sup_le_sup_left le_sup_right _)))

theorem operator {f : Module.End k V} (hf : f ∈ Algebra.adjoin k G) :
    Controlled G (fun E => E.map f) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    refine ⟨{f}, by simpa, 1, fun E W hw h => ⟨W, hw, by simp, h f (by simp)⟩⟩
  | algebraMap r =>
    apply trivial_bound
    rintro E _ ⟨x, hx, rfl⟩
    exact E.smul_mem r hx
  | add f g _ _ hf hg =>
    apply sup_bound hf hg
    rintro E _ ⟨x, hx, rfl⟩
    exact Submodule.add_mem_sup (mem_map_of_mem hx) (mem_map_of_mem hx)
  | mul f g _ _ hf hg =>
    apply combine hf hg f
    intro E B D hB hD
    change E.map (f.comp g) ≤ _
    rw [Submodule.map_comp]
    apply (Submodule.map_mono hD).trans
    rw [Submodule.map_sup, ← sup_assoc]
    exact sup_le_sup_right hB _

variable [AddCommGroup A] [Module k A]

theorem finite_test (act : A →ₗ[k] Module.End k V) (h : ∀ a, act a ∈ Algebra.adjoin k G)
    (F : Submodule k A) (hF : FiniteDimensional k F) :
    Controlled G (fun E => Submodule.map₂ act F E) := by
  classical
  obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.mp hF
  clear hF
  induction s using Finset.induction_on with
  | empty => exact trivial_bound (by simp)
  | @insert a s ha ih =>
    apply sup_bound (operator (h a)) ih
    intro E
    rw [Finset.coe_insert, Submodule.span_insert, Submodule.map₂_sup_left,
      Submodule.map₂_span_singleton_eq_map]

end GeneratorTest

/-- It suffices that the generators move a common finite space into its sum with
a space of relatively small dimension. No invertibility assumption is needed. -/
theorem folner_of_generators [AddCommGroup A] [Module k A]
    (act : A →ₗ[k] Module.End k V) (h : ∀ a, act a ∈ Algebra.adjoin k G)
    (htest : ∀ S : Finset (Module.End k V), ↑S ⊆ G → ∀ δ : ℚ, 0 < δ →
      ∃ E W : Submodule k V, FiniteDimensional k E ∧ FiniteDimensional k W ∧
        (finrank k W : ℚ) < δ * finrank k E ∧ ∀ f ∈ S, E.map f ≤ E ⊔ W) :
    Folner act := by
  intro F hF ε hε
  obtain ⟨S, hs, c, hc⟩ := GeneratorTest.finite_test act h F hF
  obtain ⟨E, W, hE, hw, hW, hf⟩ := htest S hs (ε / (c + 1)) (by positivity)
  obtain ⟨B, hB, hb, hBE⟩ := hc E W hw hf
  refine ⟨E, hE, ?_⟩
  dsimp only at hBE
  have he := Submodule.finrank_mono (sup_le le_sup_left hBE)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq E B
  have hn : finrank k ↥(E ⊔ Submodule.map₂ act F E) ≤ finrank k E + (c + 1) * finrank k W := by
    rw [add_mul, one_mul]
    omega
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hW
  have hr : (finrank k ↥(E ⊔ Submodule.map₂ act F E) : ℚ) ≤
      finrank k E + ((c : ℚ) + 1) * finrank k W := by exact_mod_cast hn
  linarith

/-- Generator test in terms of a common finite-dimensional space containing
the original subspace and all tested translates. -/
theorem folner_of_generator_expansion [AddCommGroup A] [Module k A]
    (act : A →ₗ[k] Module.End k V) (h : ∀ a, act a ∈ Algebra.adjoin k G)
    (htest : ∀ S : Finset (Module.End k V), ↑S ⊆ G → ∀ δ : ℚ, 0 < δ →
      ∃ E D : Submodule k V, FiniteDimensional k E ∧ FiniteDimensional k D ∧
        E ≤ D ∧ (finrank k D : ℚ) < (1 + δ) * finrank k E ∧ ∀ f ∈ S, E.map f ≤ D) :
    Folner act := by
  apply folner_of_generators act h
  intro S hs δ hδ
  obtain ⟨E, D, hE, hD, he, hd, hf⟩ := htest S hs δ hδ
  obtain ⟨C, hc⟩ := E.exists_isCompl
  have hW : FiniteDimensional k ↥(C ⊓ D) := Submodule.finiteDimensional_of_le inf_le_right
  have hsup : E ⊔ C ⊓ D = D := by rw [← sup_inf_assoc_of_le C he, hc.sup_eq_top, top_inf_eq]
  refine ⟨E, C ⊓ D, hE, hW, ?_, by rwa [hsup]⟩
  have hr := Submodule.finrank_sup_add_finrank_inf_eq E (C ⊓ D)
  rw [hsup, ← inf_assoc, hc.inf_eq_bot, bot_inf_eq] at hr
  simp only [finrank_bot, add_zero] at hr
  rw [hr, Nat.cast_add] at hd
  linarith

open HopfAmenability

/-- Subexponential growth along a filtration with bounded displacement for
each finite space of operators supplies strict Følner spaces. -/
theorem folner_of_subexponential [AddCommGroup A] [Module k A]
    (act : A →ₗ[k] Module.End k V) (E : ℕ → Submodule k V) (hm : Monotone E)
    (hfd : ∀ n, FiniteDimensional k (E n)) (h0 : E 0 ≠ ⊥)
    (hg : IsSubexponentialSequence (fun n => finrank k (E n)))
    (hs : ∀ F : Submodule k A, FiniteDimensional k F →
      ∃ s : ℕ, ∀ n, Submodule.map₂ act F (E n) ≤ E (n + s)) : Folner act := by
  intro F hF ε hε
  obtain ⟨s, hs⟩ := hs F hF
  have hp (n : ℕ) : 0 < finrank k (E n) := by
    let : FiniteDimensional k (E n) := hfd n
    let : Nontrivial (E n) := Submodule.nontrivial_iff_ne_bot.mpr
      (ne_bot_of_le_ne_bot h0 (hm (Nat.zero_le n)))
    exact Module.finrank_pos
  obtain ⟨n, hn⟩ := exists_succ_ratio_le_of_subexponential _
    (by simpa using hp 0) (IsSubexponentialSequence.comp_mul _ hg s) (ε / 2) (by positivity)
  refine ⟨E (s * n), hfd _, ?_⟩
  have he : E (s * n) ⊔ Submodule.map₂ act F (E (s * n)) ≤ E (s * (n+1)) := by
    rw [Nat.mul_succ]
    exact sup_le (hm (Nat.le_add_right _ _)) (hs _)
  let : FiniteDimensional k (E (s * (n+1))) := hfd _
  exact (Nat.cast_le.mpr (Submodule.finrank_mono he)).trans_lt
    (hn.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by exact_mod_cast hp (s * n))))

end ExtensiveAmenability
