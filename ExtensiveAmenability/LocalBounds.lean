/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.MatrixGenerators

/-! # Uniform locality and finite coordinate bounds -/

@[expose] public section

namespace ExtensiveAmenability.Local
noncomputable section

open Module Words MatrixLie
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k : Type*} [Field k] {w : Word} {r s : ℕ}
local notation "A" => ringOf k w
local notation "B" => Mat (ringOf k w)

def LocalMat (w : Word) (r : ℕ) (a : Mat (ringOf k w)) :=
  ∀ p q, IsLocal w r (a p q).val

theorem radius (a : B) : ∃ r, LocalMat w r a := by
  choose d hd using fun p q => local_of_mem (a p q).property
  exact ⟨Finset.univ.sup (fun t : Idx × Idx => d t.1 t.2), fun p q =>
    (hd p q).mono (Finset.le_sup (f := fun t : Idx × Idx => d t.1 t.2)
      (Finset.mem_univ (p,q)))⟩

theorem uniform (t : Finset B) : ∃ r, ∀ a ∈ t, LocalMat w r a := by
  choose d hd using (radius (k := k) (w := w))
  exact ⟨t.sup d,fun a ha p q => (hd a p q).mono (Finset.le_sup ha)⟩

theorem LocalMat.mul {a b : B} (ha : LocalMat w r a) (hb : LocalMat w s b) :
    LocalMat w (r+s) (a*b) := by
  intro p q
  rw [Matrix.mul_apply]
  change IsLocal w (r+s) ((ringOf k w).val (∑ t, a p t * b t q))
  rw [map_sum]
  apply (space k w (r+s)).sum_mem
  intro t _
  exact (ha p t).mul (hb t q)

theorem LocalMat.lie {a b : B} (ha : LocalMat w r a) (hb : LocalMat w s b) :
    LocalMat w (r+s) ⁅a,b⁆ := by
  intro p q
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply]
  exact (space k w (r+s)).sub_mem (ha.mul hb p q) ((hb.mul ha p q).mono (by omega))

def region (k : Type*) [Field k] (w : Word) (r : ℕ) :
    Submodule k (sl k (ringOf k w)) where
  carrier := {a | LocalMat w r a.val}
  zero_mem' := fun _ _ => (space k w r).zero_mem
  add_mem' := fun {_ _} ha hb p q => (space k w r).add_mem (ha p q) (hb p q)
  smul_mem' := fun c _ ha p q => (space k w r).smul_mem c (ha p q)

theorem window_block {i j : ℤ}
    (h : block w (2 * r + 1) (i - r) = block w (2 * r + 1) (j - r)) : Window w r i j := by
  intro t ht
  let a : Fin (2 * r + 1) := ⟨(t+r).toNat,by omega⟩
  have he := congrFun h a
  unfold block at he
  dsimp [a] at he
  convert he using 2 <;> omega

def sample (w : Word) (r : ℕ) (v : Patterns w (2 * r + 1)) : ℤ :=
  v.property.choose + r

def readout (k : Type*) [Field k] (w : Word) (r : ℕ) :
    region k w r →ₗ[k] (Idx × Idx × ↥(offsets r) × Patterns w (2*r+1) → k) where
  toFun a t :=
    let i := sample w r t.2.2.2
    entry (a.val.val t.1 t.2.1).val i (i+t.2.2.1.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_inj : Function.Injective (readout k w r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro p q
  apply Subtype.ext
  apply entry_ext
  intro i j
  have hl : IsLocal w r (a.val.val p q).val := a.property p q
  change entry (a.val.val p q).val i j = 0
  by_cases h : r < (i-j).natAbs
  · exact hl.band i j h
  let v := atPos w (2*r+1) (i-r)
  let t : ↥(offsets r) := ⟨j-i,mem_offsets.mpr (by omega)⟩
  let u := sample w r v
  have hw : Window w r i u := by
    apply window_block
    rw [show u - r = v.property.choose from add_sub_cancel_right _ _]
    exact v.property.choose_spec.symm
  rw [hl.same i j u (u+t.val) (by dsimp [t]; omega) hw]
  exact congrFun ha (p,q,t,v)

theorem dim_region (k : Type*) [Field k] (w : Word) (r : ℕ) :
    finrank k (region k w r) ≤ 25 * ((2*r+1) * complexity w (2*r+1)) := by
  classical
  have hc : (offsets r).card = 2*r+1 := by rw [offsets, Int.card_Icc]; omega
  have h := LinearMap.finrank_le_finrank_of_injective (read_inj (k := k) (w := w) (r := r))
  simpa [Module.finrank_pi, complexity, Idx, hc, ← mul_assoc,
    show 5 * 5 = (25 : ℕ) by decide] using h

end
end ExtensiveAmenability.Local
