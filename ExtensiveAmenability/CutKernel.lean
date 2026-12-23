/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Cut
public import ExtensiveAmenability.Adjoint

/-! # Local finite dimensionality of the cut kernel -/

@[expose] public section

namespace ExtensiveAmenability.Finitary
noncomputable section

open Words Local MatrixLie HopfAmenability
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
set_option backward.isDefEq.respectTransparency true
variable (k : Type*) [Field k] (w : Word) (n r : ℕ)
local notation "B" => Mat (ringOf k w)

def good : Submodule k (Op k) where
  carrier := {a | IsLocal w (n + r) a ∧ Respects n a}
  zero_mem' := ⟨(Local.space k w _).zero_mem,fun _ _ h => (h rfl).elim⟩
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,h'⟩
    refine ⟨(Local.space k w _).add_mem ha hb,fun i j he => ?_⟩
    by_cases hx : entry a i j = 0
    · exact h' _ _ (fun hy => he (by rw [entry_add,hx,hy,add_zero]))
    exact h _ _ hx
  smul_mem' := by
    rintro c a ⟨ha,h⟩
    exact ⟨(Local.space k w _).smul_mem c ha,fun i j he =>
      h _ _ (fun hy => he (by rw [entry_smul,hy,mul_zero]))⟩

def rightStable : Subalgebra k (Op k) where
  carrier := {b | ∀ a ∈ good k w n r, a*b ∈ good k w n r}
  algebraMap_mem' c a ha := by
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ ha
  add_mem' := by
    intro b c hb hc a ha
    rw [mul_add]
    exact Submodule.add_mem _ (hb a ha) (hc a ha)
  mul_mem' := by
    intro b c hb hc a ha
    rw [← mul_assoc]
    exact hc _ (hb a ha)

theorem stable_local {a : Op k} (h : a ∈ rightStable k w n r) : IsLocal w (n + r) a := by
  have h1 : (1 : Op k) ∈ good k w n r := by
    refine ⟨one_local,fun i j he m => ?_⟩
    have : j = i := by by_contra hne; simp [hne] at he
    rw [this]
  have he := h 1 h1
  rw [one_mul] at he
  exact he.1

theorem stable_mul {a b : B} (ha : ∀ p q, (a p q).val ∈ rightStable k w n r)
    (hb : ∀ p q, (b p q).val ∈ rightStable k w n r) (p q : Idx) :
    ((a*b) p q).val ∈ rightStable k w n r := by
  rw [Matrix.mul_apply]
  change (ringOf k w).val (∑ i, a p i * b i q) ∈ _
  rw [map_sum]
  exact Subalgebra.sum_mem _ (fun i _ => mul_mem (ha p i) (hb i q))

def boundedKernel : LieSubalgebra k (kernel k w) where
  carrier := {a | ∀ p q, (a.val p q).val ∈ rightStable k w n r}
  zero_mem' := fun _ _ => zero_mem _
  add_mem' := fun {_ _} ha hb p q => add_mem (ha p q) (hb p q)
  smul_mem' := fun c _ ha p q => Subalgebra.smul_mem _ (ha p q) c
  lie_mem' := by
    intro a b ha hb p q
    exact sub_mem (stable_mul k w n r ha hb p q) (stable_mul k w n r hb ha p q)

set_option synthInstance.maxHeartbeats 80000 in
-- The target inherits its module structure through two nested Lie subalgebras.
def coords : boundedKernel k w n r →ₗ[k]
    (Idx × Idx × ↥(offsets (n + r)) × Patterns w (2 * (n + r) + 1) → k) where
  toFun a t :=
    let i := sample w (n + r) t.2.2.2
    entry (a.val.val t.1 t.2.1).val i (i+t.2.2.1.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option synthInstance.maxHeartbeats 80000 in
-- The coordinate map and target use the same nested module instances.
theorem bounded_finite : FiniteDimensional k (boundedKernel k w n r) := by
  classical
  apply FiniteDimensional.of_injective (coords k w n r)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro p q
  apply Subtype.ext
  apply entry_ext
  intro i j
  let d := n+r
  have hl := stable_local k w n r (a.property p q)
  change entry (a.val.val p q).val i j = 0
  by_cases h : d < (i-j).natAbs
  · exact hl.band i j h
  let v := atPos w (2*d+1) (i-d)
  let t : ↥(offsets d) := ⟨j-i,mem_offsets.mpr (by omega)⟩
  let u := sample w d v
  have hw : Window w d i u := by
    apply window_block
    rw [show u - d = v.property.choose from add_sub_cancel_right _ _]
    exact v.property.choose_spec.symm
  rw [hl.same i j u (u+t.val) (by dsimp [t]; omega) hw]
  exact congrFun ha (p,q,t,v)

theorem locally_finite (hw : Toeplitz w) :
    IsLocallyFiniteDimensionalLieAlgebra k (kernel k w) := by
  classical
  intro D hD
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp hD
  obtain ⟨r,hr⟩ := Local.uniform (s.image Subtype.val)
  obtain ⟨n,hn,hp⟩ := common hw (offsets (2*r))
  refine ⟨boundedKernel k w n r,?_,bounded_finite k w n r⟩
  rw [← hs]
  apply Submodule.span_le.mpr
  intro a ha p q
  have hlocal := hr a.val (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  have hcut := repeat_cuts a.property hlocal hp p q
  intro b hb
  exact ⟨bounded_mul hn hb.1 (hlocal p q) hb.2 hcut, hb.2.mul hcut⟩


theorem amenable_matrix (hw : Toeplitz w) : LieAmenable k B := by
  apply Orbit.cocycle (extensive k w) (cut k w) (cocycle k w)
    (kernel k w) (fun _ => Iff.rfl)
  exact lie_regular.mpr (IsLocallyFiniteDimensionalLieAlgebra.isAmenableLieAlgebra
    (locally_finite k w hw))

theorem amenable (hw : Toeplitz w) : LieAmenable k (model k w) := by
  apply lie_regular.mpr
  apply isAmenableLieAlgebra_quotient (π k (ringOf k w)) (onto _ _)
  exact palomar_lie_descent (sl k (ringOf k w)).incl (fun _ _ e => Subtype.ext e)
    (lie_regular.mp (amenable_matrix k w hw))


end
end ExtensiveAmenability.Finitary
