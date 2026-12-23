/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.PSZ.Action

/-! # First-level sections of the PSZ action

The subspace T consists of sums of truncated monomials with coefficients in L.
Every element of L is a scalar multiple of d plus a member of T. For the
constant coefficient we use a relation (Below), so no choice of decomposition
is needed. The section relation is functional and onto.
-/

@[expose] public section
noncomputable section
namespace HopfAmenability.PSZ
universe u
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k : Type u} [Field k] {p : ℕ}

def T (k : Type u) [Field k] (p : ℕ) : Submodule k (Op k) :=
  Submodule.span k {x | ∃ i < p, ∃ a ∈ L k p, x = lift k p i a}

theorem lm (i : ℕ) {a : Op k} (ha : a ∈ L k p) : lift k p i a ∈ T k p := by
  by_cases h : i < p
  · exact Submodule.subset_span ⟨i, h, a, ha, rfl⟩
  rw [high (by omega : p ≤ i)]
  exact Submodule.zero_mem _

theorem tind {P : Op k → Prop} (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (r : k) x, P x → P (r • x))
    (hl : ∀ i < p, ∀ a ∈ L k p, P (lift k p i a))
    {x} (hx : x ∈ T k p) : P x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, h, a, b, rfl⟩ := hx; exact hl i h a b
  | zero => exact hz
  | add x y _ _ h g => exact ha x y h g
  | smul r x _ h => exact hs r x h

theorem tt {x y : Op k} (hx : x ∈ T k p) (hy : y ∈ T k p) : ⁅x, y⁆ ∈ T k p := by
  refine tind (P := fun x => ⁅x, y⁆ ∈ T k p) ?_ ?_ ?_ ?_ hx
  · rw [zero_lie]; exact Submodule.zero_mem _
  · intro a b h g; rw [add_lie]; exact Submodule.add_mem _ h g
  · intro r a h; rw [smul_lie]; exact Submodule.smul_mem _ r h
  · intro i hi a ha
    refine tind (P := fun y => ⁅lift k p i a, y⁆ ∈ T k p) ?_ ?_ ?_ ?_ hy
    · rw [lie_zero]; exact Submodule.zero_mem _
    · intro b c h g; rw [lie_add]; exact Submodule.add_mem _ h g
    · intro r b h; rw [lie_smul]; exact Submodule.smul_mem _ r h
    · intro j hj b hb; rw [ll]; exact lm _ ((L k p).lie_mem ha hb)

def Below (x a : Op k) := ∀ f, slice k 0 (x f) = a (slice k 0 f)

theorem below_lie {x y a b : Op k} (h : Below x a) (g : Below y b) :
    Below ⁅x, y⁆ ⁅a, b⁆ := by
  intro f
  change slice k 0 (x (y f) - y (x f)) = _
  rw [map_sub, h, g, g, h]
  rfl

theorem unique {x a b : Op k} (h : Below x a) (g : Below x b) : a = b := by
  apply LinearMap.ext
  intro f
  let F : V k := fun w => f w.tail
  exact (h F).symm.trans (g F)

variable [Fact p.Prime]
theorem pos : 0 < p := (Fact.out : p.Prime).pos
theorem two : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem below0 (a : Op k) : Below (lift k p 0 a) a := by
  intro f; rw [slift, ite_eq_left ⟨le_rfl, pos⟩]

omit [Fact p.Prime] in
theorem belowS {i : ℕ} (h : 0 < i) (a : Op k) : Below (lift k p i a) 0 := by
  intro f; rw [slift, ite_eq_right (by omega)]; rfl

theorem bv : Below (v k p) (d k p) := by
  intro f
  rw [recursion (pos (p := p)), LinearMap.add_apply, map_add, below0,
    belowS (show 0 < p-1 by have := two (p := p); omega)]
  simp

theorem tb {x : Op k} (hx : x ∈ T k p) : ∃ a ∈ L k p, Below x a := by
  refine tind (P := fun x => ∃ a ∈ L k p, Below x a) ?_ ?_ ?_ ?_ hx
  · exact ⟨0, (L k p).zero_mem, by intro f; simp⟩
  · intro a b h g
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, g⟩ := g
    exact ⟨_, (L k p).add_mem hx hy, by intro f; rw [LinearMap.add_apply, map_add, h, g]; rfl⟩
  · intro r b h
    obtain ⟨x, hx, h⟩ := h
    exact ⟨_, (L k p).smul_mem r hx, by intro f; rw [LinearMap.smul_apply, map_smul, h]; rfl⟩
  · intro i hi a ha
    cases i with
    | zero => exact ⟨_, ha, below0 a⟩
    | succ i => exact ⟨0, (L k p).zero_mem, belowS (Nat.succ_pos i) a⟩

variable [CharP k p]
omit [Fact p.Prime] in
theorem dt {x : Op k} (hx : x ∈ T k p) : ⁅d k p, x⁆ ∈ T k p := by
  refine tind (P := fun x => ⁅d k p, x⁆ ∈ T k p) ?_ ?_ ?_ ?_ hx
  · rw [lie_zero]; exact Submodule.zero_mem _
  · intro a b h g; rw [lie_add]; exact Submodule.add_mem _ h g
  · intro r a h; rw [lie_smul]; exact Submodule.smul_mem _ r h
  · intro i hi a ha; rw [dl i hi]; exact Submodule.smul_mem _ _ (lm _ ha)

theorem decomp {x : Op k} (hx : x ∈ L k p) : ∃ r : k, x - r • d k p ∈ T k p := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x h =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact ⟨1, by simp⟩
    refine ⟨0, ?_⟩
    rw [zero_smul, sub_zero, recursion (pos (p := p))]
    exact Submodule.add_mem _ (lm _ dm) (lm _ vm)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ h g =>
    obtain ⟨r, h⟩ := h
    obtain ⟨s, g⟩ := g
    exact ⟨r+s, by rw [add_smul, add_sub_add_comm]; exact Submodule.add_mem _ h g⟩
  | smul r x _ h =>
    obtain ⟨s, h⟩ := h
    exact ⟨r*s, by rw [mul_smul, ← smul_sub]; exact Submodule.smul_mem _ r h⟩
  | lie x y _ _ h g =>
    obtain ⟨r, h⟩ := h
    obtain ⟨s, g⟩ := g
    refine ⟨0, ?_⟩
    rw [zero_smul, sub_zero, ← sub_add_cancel x (r • d k p), ← sub_add_cancel y (s • d k p),
      add_lie, lie_add, lie_add, lie_smul, smul_lie, smul_lie, lie_smul, lie_self,
      smul_zero, smul_zero, add_zero, ← lie_skew (x - r • d k p) (d k p)]
    exact Submodule.add_mem _ (Submodule.add_mem _ (tt h g)
      (Submodule.smul_mem _ _ (Submodule.neg_mem _ (dt h)))) (Submodule.smul_mem _ _ (dt g))




omit [Fact p.Prime] in
theorem nz {i : ℕ} (h : 0 < i) (hi : i < p) : (i : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p]
  exact Nat.not_dvd_of_pos_of_lt h hi

omit [Fact p.Prime] in
theorem lower {a : Op k} {i : ℕ} (hi : i < p) (h : lift k p i a ∈ L k p)
    (j : ℕ) (hj : j ≤ i) : lift k p j a ∈ L k p := by
  induction i with
  | zero => rwa [show j = 0 by omega]
  | succ i ih =>
    by_cases e : j = i+1
    · rwa [e]
    have g := (L k p).lie_mem dm h
    rw [dl _ hi] at g
    have f := (L k p).smul_mem ((↑(i+1) : k)⁻¹) g
    rw [inv_smul_smul₀ (nz (by omega) hi)] at f
    exact ih (by omega) f (by omega)

theorem topV : lift k p (p-2) (v k p) ∈ L k p := by
  have h := (L k p).lie_mem dm (vm (k := k) (p := p))
  have hp := two (p := p)
  have ht : p-1 < p := by omega
  have e : ⁅d k p, v k p⁆ = ((p-1 : ℕ) : k) • lift k p (p-2) (v k p) := by
    conv => lhs; rhs; rw [recursion (pos (p := p))]
    rw [lie_add, dl _ pos, dl _ ht, Nat.cast_zero, zero_smul, zero_add, Nat.sub_sub]
  rw [e] at h
  have g := (L k p).smul_mem (((p-1 : ℕ) : k)⁻¹) h
  rwa [inv_smul_smul₀ (nz (by omega) ht)] at g

theorem lv : lift k p 0 (v k p) ∈ L k p :=
  lower (by have := two (p := p); omega : p-2 < p) topV 0 (Nat.zero_le _)


theorem recurrence {a : Op k} (ha : a ∈ L k p) :
    ∃ x ∈ L k p, Below x a := by
  induction ha using LieSubalgebra.lieSpan_induction with
  | mem a h =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact ⟨_, vm, bv⟩
    exact ⟨_, lv, below0 _⟩
  | zero => exact ⟨0, (L k p).zero_mem, by intro f; simp⟩
  | add _ _ _ _ h g =>
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, g⟩ := g
    exact ⟨_, (L k p).add_mem hx hy, by intro f; rw [LinearMap.add_apply, map_add, h, g]; rfl⟩
  | smul r _ _ h =>
    obtain ⟨x, hx, h⟩ := h
    exact ⟨_, (L k p).smul_mem r hx, by intro f; rw [LinearMap.smul_apply, map_smul, h]; rfl⟩
  | lie _ _ _ _ h g =>
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, g⟩ := g
    exact ⟨_, (L k p).lie_mem hx hy, below_lie h g⟩

omit [CharP k p] in
theorem dnot : d k p ∉ T k p := by
  intro h
  obtain ⟨a, _, ha⟩ := tb h
  let f : V k := fun w => if w = [1] then 1 else 0
  have e := ha f
  have z : slice k 0 f = 0 := by funext w; simp [slice, f]
  rw [z, map_zero] at e
  have g : d k p f [0] = 0 := congrFun e []
  simp [d_cons, f, show 1 < p from two] at g

omit [CharP k p] in
theorem vt : v k p ∈ T k p := by
  rw [recursion (pos (p := p))]
  exact Submodule.add_mem _ (lm _ dm) (lm _ vm)

omit [CharP k p] in
theorem nonzeroD : d k p ≠ 0 := by
  intro e
  exact dnot (k := k) (p := p) (e.symm ▸ (T k p).zero_mem)

end HopfAmenability.PSZ
