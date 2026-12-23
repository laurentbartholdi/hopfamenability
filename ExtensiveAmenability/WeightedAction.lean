/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.WeightedSymmetric

/-! # A weighted sufficient condition for extensive amenability of Lie modules -/

@[expose] public section

namespace ExtensiveAmenability.Weighted
noncomputable section

open UniversalEnvelopingAlgebra Module HopfAmenability TensorProduct

variable {k V A : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
variable (E : ℕ → Submodule k V)

def Moves (r : ℕ) (f : End k V) : Prop :=
  ∀ n, ∀ x ∈ E n, f x ∈ E (n + r)

theorem Moves.mono (hm : Monotone E) {r s : ℕ} {f : End k V} (h : Moves E r f)
    (hrs : r ≤ s) : Moves E s f :=
  fun n x hx => hm (Nat.add_le_add_left hrs _) (h n x hx)

def controlled (hm : Monotone E) : Subalgebra k (End k V) where
  carrier := {f | ∃ r, Moves E r f}
  add_mem' := by
    rintro f g ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨max r s, fun n x hx => Submodule.add_mem _
      (Moves.mono E hm hr (le_max_left _ _) n x hx)
      (Moves.mono E hm hs (le_max_right _ _) n x hx)⟩
  mul_mem' := by
    rintro f g ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨s+r, fun n x hx => by rw [← add_assoc]; exact hr _ _ (hs n x hx)⟩
  algebraMap_mem' c := ⟨0,fun n x hx => (E n).smul_mem c hx⟩

theorem uniform (hm : Monotone E) (act : A →ₗ[k] End k V)
    (ha : ∀ a, act a ∈ controlled E hm) (F : Submodule k A) (hF : FiniteDimensional k F) :
    ∃ s, ∀ n, Submodule.map₂ act F (E n) ≤ E (n + s) := by
  classical
  obtain ⟨t,ht⟩ := Module.Finite.iff_fg.mp hF
  choose r hr using (show ∀ a, ∃ s, Moves E s (act a) from ha)
  refine ⟨t.sup r,fun n => Submodule.map₂_le.mpr ?_⟩
  intro a hx y hy
  rw [← ht] at hx
  induction hx using Submodule.span_induction with
  | mem a h => exact Moves.mono E hm (hr a) (Finset.le_sup h) n y hy
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

variable {M L ι : Type*} [AddCommGroup M] [Module k M] [LieRing L] [LieAlgebra k L]
  [LieRingModule L M] [LieModule k L M]
variable (k) (v : ι → M) (d : ι → ℕ)
local notation "S" => SymmetricAlgebra k M
local notation "U" => UniversalEnvelopingAlgebra k L
local notation "W" => layer k v d
local notation "C" => controlled (layer k v d) (mono k v d)

def letters (n : ℕ) : Submodule k M := Submodule.span k (v '' {i | d i ≤ n})

theorem letter {m : M} {n : ℕ} (hm : m ∈ letters k v d n) :
    SymmetricAlgebra.ι k M m ∈ W n := by
  induction hm using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact mono k v d hi (gen k v d i)
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

theorem deriv (x : L) (r : ℕ) (h : ∀ i, ⁅x, v i⁆ ∈ letters k v d (d i + r))
    (l : List ι) :
    lieSymAction (UniversalEnvelopingAlgebra.ι k x) (prod k v l) ∈ W (pbwListWeight d l + r) := by
  induction l with
  | nil =>
    rw [show prod k v [] = 1 from rfl, Orbit.deriv_one]
    exact Submodule.zero_mem _
  | cons i l ih =>
    rw [show prod k v (i::l) = SymmetricAlgebra.ι k M (v i) * prod k v l from rfl,
      lieSymAction_mul, lieSymAction_ι]
    have he : pbwListWeight d (i::l) = d i + pbwListWeight d l := rfl
    rw [he]
    apply Submodule.add_mem
    · rw [add_right_comm]
      exact mul k v d (letter k v d (h i)) (prod_mem k v d l)
    · rw [add_assoc]
      exact mul k v d (gen k v d i) ih

theorem actor (h : ∀ x : L, ∃ r, ∀ i, ⁅x,v i⁆ ∈ letters k v d (d i + r)) (u : U) :
    lieSymAction u ∈ C := by
  have hi (x : L) : lieSymAction (UniversalEnvelopingAlgebra.ι k x) ∈ C := by
    obtain ⟨r,hr⟩ := h x
    refine ⟨r,fun n s hs => ?_⟩
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨l,hl,rfl⟩ := hs
      exact mono k v d (Nat.add_le_add_right hl _) (deriv k v d x r hr l)
    | zero => simp
    | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
    | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h
  let e := Basis.ofVectorSpace k L
  let : LinearOrder (Basis.ofVectorSpaceIndex k L) := WellOrderingRel.isWellOrder.linearOrder
  have hu : u ∈ Submodule.span k (Set.range (orderedMonomialBasis e)) := by
    rw [Basis.span_eq]; trivial
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
  | smul a _ _ h => rw [map_smul]; exact Subalgebra.smul_mem _ h _
  | mem u hu =>
    obtain ⟨l,rfl⟩ := hu
    rw [orderedMonomialBasis_apply, orderedMonomial]
    induction l.val with
    | nil => simp
    | cons i l ih =>
      rw [pbwMonomial_cons, map_mul]
      exact mul_mem (hi _) ih


theorem multiplier (hv : Submodule.span k (Set.range v) = ⊤) (s : S) :
    LinearMap.mul k S s ∈ C := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap c =>
    exact ⟨0, fun n t ht => by
      change algebraMap k S c * t ∈ W n
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ht⟩
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha hb =>
    rw [show LinearMap.mul k S (a*b) = LinearMap.mul k S a * LinearMap.mul k S b from
      LinearMap.ext (fun x => mul_assoc a b x)]
    exact mul_mem ha hb
  | ι m =>
    have hm : m ∈ Submodule.span k (Set.range v) := by rw [hv]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨d i,fun n t ht => by
        rw [add_comm]; exact mul k v d (gen k v d i) ht⟩
    | add x y _ _ h g => rw [map_add, map_add]; exact add_mem h g
    | smul a _ _ h => rw [map_smul, map_smul]; exact Subalgebra.smul_mem _ h _
    | zero => simp

theorem extensive [Nonempty ι]
    (hv : Submodule.span k (Set.range v) = ⊤)
    (hp : ∀ i, 0 < d i) (hf : ∀ n, Finite (WeightSublevel d n))
    (hc : IsSubexponentialSequence (fun n => Nat.card (WeightSublevel d n)))
    (h : ∀ x : L, ∃ r, ∀ i, ⁅x,v i⁆ ∈ letters k v d (d i + r)) :
    LieExtAmenable k L M := by
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  refine ⟨lieSymAction, lieSymAction_ι, lieSymAction_mul, ?_⟩
  apply folner_of_subexponential _ W (mono k v d) (finite k v d hp hf) _
    (growth k v d hp hf hc)
  · apply uniform W (mono k v d)
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul s u =>
      exact mul_mem (multiplier k v d hv s) (actor k v d h u)
  · intro he
    have h1 := one k v d
    rw [he] at h1
    exact one_ne_zero h1


end
end ExtensiveAmenability.Weighted
