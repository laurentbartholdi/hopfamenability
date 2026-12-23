/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.PSZ.Detection

/-! # Non-elementarity of the PSZ Lie algebra

Avoid excludes L as a quotient of a subalgebra. Small collects the elements
of ideals of L that occur as such subquotients. Passing to the graph of a
section preserves this property. Detection then rules out every nonzero
such ideal, which is the key extension step for the elementary hierarchy.
-/

@[expose] public section
noncomputable section
namespace HopfAmenability.PSZ
universe u
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k : Type u} [Field k] {p : ℕ}

open _root_.LieSubalgebra
variable {H A : Type u} [LieRing H] [LieAlgebra k H] [LieRing A] [LieAlgebra k A]

def D (k : Type u) [Field k] (p : ℕ) : L k p := ⟨_, dm⟩
def Vgen (k : Type u) [Field k] (p : ℕ) : L k p := ⟨_, vm⟩

theorem gen {S : LieSubalgebra k (L k p)} (h : D k p ∈ S) (g : Vgen k p ∈ S) :
    S = ⊤ := by
  apply top_unique
  intro x _
  have le : L k p ≤ S.map (L k p).incl := by
    apply lieSpan_le.mpr
    rintro a (rfl | ha)
    · exact ⟨_, h, rfl⟩
    obtain rfl : a = v k p := ha
    exact ⟨_, g, rfl⟩
  obtain ⟨y, hy, e⟩ := le x.property
  exact (show y=x from Subtype.ext e) ▸ hy

theorem onto (g : H →ₗ⁅k⁆ L k p) (h : D k p ∈ g.range) (t : Vgen k p ∈ g.range) :
    Function.Surjective g := fun x => show x ∈ g.range by rw [gen h t]; trivial

def graph (g : H →ₗ⁅k⁆ L k p) : LieSubalgebra k (H × L k p) where
  carrier := {x | Below (g x.1).val x.2.val}
  zero_mem' := by
    change Below (g 0).val 0
    rw [map_zero]; intro f; simp
  add_mem' := by
    intro x y hx hy
    change Below (g x.1).val x.2.val at hx
    change Below (g y.1).val y.2.val at hy
    change Below (g (x.1+y.1)).val (x.2.val+y.2.val)
    rw [map_add]
    intro f
    change slice k 0 (((g x.1).val + (g y.1).val) f) = _
    rw [LinearMap.add_apply, map_add, hx, hy]; rfl
  smul_mem' := by
    intro r x hx
    change Below (g x.1).val x.2.val at hx
    change Below (g (r • x.1)).val (r • x.2.val)
    rw [map_smul]
    intro f
    change slice k 0 ((r • (g x.1).val : Op k) f) = _
    rw [LinearMap.smul_apply, map_smul, hx]; rfl
  lie_mem' := by
    intro x y hx hy
    change Below (g ⁅x.1, y.1⁆).val _
    rw [LieHom.map_lie]
    exact below_lie hx hy

def fst (g : H →ₗ⁅k⁆ L k p) : graph g →ₗ⁅k⁆ H where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def snd (g : H →ₗ⁅k⁆ L k p) : graph g →ₗ⁅k⁆ L k p where
  toFun x := x.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

theorem fstzero (g : H →ₗ⁅k⁆ L k p) (x : graph g) (h : g (fst g x) = 0) :
    snd g x = 0 := by
  have z : Below (g (fst g x)).val (snd g x).val := x.property
  rw [h] at z
  exact Subtype.ext (unique z (by intro f; simp))

def Avoid (k : Type u) [Field k] (p : ℕ) (A : Type u) [LieRing A] [LieAlgebra k A] :=
  ∀ (H : Type u) [LieRing H] [LieAlgebra k H] (f : H →ₗ⁅k⁆ A) (g : H →ₗ⁅k⁆ L k p),
    Function.Surjective g → (∀ x, f x = 0 → g x = 0) → False

def Small (k : Type u) [Field k] (p : ℕ) (A : Type u) [LieRing A] [LieAlgebra k A]
    (a : Op k) : Prop :=
  ∃ (H : Type u) (_ : LieRing H) (_ : LieAlgebra k H) (f : H →ₗ⁅k⁆ A) (g : H →ₗ⁅k⁆ L k p),
    (∀ x, f x = 0 → g x = 0) ∧ (∀ (x : H) (y : L k p), ⁅y, g x⁆ ∈ g.range) ∧
    ∃ x, (g x).val = a

variable [Fact p.Prime] [CharP k p]
theorem small_zero (ha : Avoid k p A) {x} (hx : Small k p A x) : x = 0 := by
  apply vanishes (P := Small k p A) _ _ _ _ _ hx
  · rintro _ ⟨H, _, _, f, g, e, b, x, rfl⟩; exact (g x).property
  · rintro _ y ⟨H, _, _, f, g, e, b, x, rfl⟩ hy
    obtain ⟨z, hz⟩ := b x ⟨y, hy⟩
    exact ⟨H, _, _, f, g, e, b, z, congrArg Subtype.val hz⟩
  · rintro r _ ⟨H, _, _, f, g, e, b, x, rfl⟩
    exact ⟨H, _, _, f, g, e, b, r • x, by rw [map_smul]; rfl⟩
  · rintro _ a ⟨H, _, _, f, g, e, b, x, rfl⟩ h m
    refine ⟨graph g, _, _, f.comp (fst g), snd g, fun z hz => fstzero g z (e _ hz), ?_,
      ⟨(x, ⟨a, h⟩), m⟩, rfl⟩
    intro z y
    obtain ⟨w, hw, t⟩ := recurrence y.property
    obtain ⟨u, hu⟩ := b (fst g z) ⟨w, hw⟩
    refine ⟨⟨(u, ⁅y, snd g z⁆), ?_⟩, rfl⟩
    change Below (g u).val _
    change g u = ⁅(⟨w, hw⟩ : L k p), g (fst g z)⁆ at hu
    rw [hu]
    exact below_lie t z.property
  · rintro ⟨H, _, _, f, g, e, b, x, h⟩
    have hv : Vgen k p ∈ g.range := ⟨x, Subtype.ext h⟩
    have hl : (⟨_, lv⟩ : L k p) ∈ g.range := by
      let P : Op k → Prop := fun a => ∃ z, (g z).val = a
      have r : P (lift k p 0 (v k p)) := by
        apply fromV (P := P) _ _ ⟨x, h⟩
        · rintro _ ⟨u, rfl⟩
          obtain ⟨w, hw⟩ := b u (D k p)
          exact ⟨w, congrArg Subtype.val hw⟩
        · rintro r _ ⟨u, rfl⟩
          exact ⟨r • u, by rw [map_smul]; rfl⟩
      obtain ⟨w, hw⟩ := r
      exact ⟨w, Subtype.ext hw⟩
    obtain ⟨w, hw⟩ := hl
    change g w = (⟨_, lv⟩ : L k p) at hw
    apply ha (graph g) (f.comp (fst g)) (snd g) _ (fun z hz => fstzero g z (e _ hz))
    apply onto
    · exact ⟨⟨(x, D k p), by change Below (g x).val _; rw [h]; exact bv⟩, rfl⟩
    · exact ⟨⟨(w, Vgen k p), by change Below (g w).val _; rw [hw]; exact below0 _⟩, rfl⟩


theorem extend {I : LieIdeal k A} (hi : Avoid k p I) (hq : Avoid k p (A ⧸ I)) :
    Avoid k p A := by
  intro H _ _ f g hg he
  let J := I.comap f
  let u : J →ₗ⁅k⁆ I := {
    toLinearMap := (f.toLinearMap.comp J.toSubmodule.subtype).codRestrict
      I.toSubmodule (fun x => x.property)
    map_lie' := fun {x y} => Subtype.ext (f.map_lie x y) }
  apply hq H ((LieIdeal.quotientMkLieHom I).comp f) g hg
  intro x hx
  have h : x ∈ J := (show f x ∈ I from LieSubmodule.Quotient.mk_eq_zero'.mp hx)
  apply Subtype.ext
  apply small_zero hi
  refine ⟨J, _, _, u, g.comp J.toLieSubalgebra.incl, fun a e => he a (congrArg Subtype.val e),
    ?_, ⟨x, h⟩, rfl⟩
  intro a y
  obtain ⟨b, rfl⟩ := hg y
  exact ⟨⟨⁅b, a.val⁆, J.lie_mem a.property⟩, g.map_lie _ _⟩


theorem infinite : ¬ FiniteDimensional k (L k p) := by
  intro h
  let g := (LieHom.id : L k p →ₗ⁅k⁆ L k p)
  have inj : Function.Injective (fst g).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (Prod.ext hx (fstzero g x hx))
  have sur : Function.Surjective (snd g).toLinearMap := by
    intro a
    obtain ⟨x, hx, m⟩ := recurrence a.property
    exact ⟨⟨(⟨x, hx⟩, a), m⟩, rfl⟩
  let := FiniteDimensional.of_injective _ inj
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    (LinearMap.finrank_le_finrank_of_surjective sur)
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj (D k p)
  have z : Below ((fst g) x).val (snd g x).val := x.property
  change fst g x = D k p at hx
  rw [hx] at z
  let f : V k := fun w => if w = [1] then 1 else 0
  have e := z f
  have zz : slice k 0 f = 0 := by funext w; simp [slice, f]
  rw [zz, map_zero] at e
  have t : d k p f [0] = 0 := congrFun e []
  simp [d_cons, f, show 1 < p from two] at t

theorem noncomm : ⁅D k p, Vgen k p⁆ ≠ 0 := by
  intro h
  have e : ⁅d k p, v k p⁆ = 0 := congrArg Subtype.val h
  rw [dv] at e
  have hp := two (p := p)
  have z := (smul_eq_zero.mp e).resolve_left (nz (by omega) (by omega : p-1 < p))
  have l := fall (P := fun a : Op k => a = 0)
    (by rintro _ rfl; rw [lie_zero]) (by rintro r _ rfl; rw [smul_zero])
    (by omega : p-2 < p) z
  have b : Below (lift k p 0 (v k p)) (v k p) := below0 _
  rw [l] at b
  have t : v k p = 0 := unique b (by intro f; simp)
  have m := bv (k := k) (p := p)
  rw [t] at m
  exact nonzeroD (unique m (by intro f; simp))

theorem outside : ¬ IsElementaryLieObject.{u, u, u} (LieAlgebraObject.of k (L k p)) := by
  suffices ∀ A : LieAlgebraObject.{u, u} k, IsElementaryLieObject.{u, u, u} A →
      Avoid k p A.Carrier from fun h =>
    this _ h (L k p) LieHom.id LieHom.id Function.surjective_id (fun _ hx => hx)
  intro A h
  induction h with
  | finiteDimensional A h =>
    intro H _ _ f g hg he
    let u := f.toLinearMap
    obtain ⟨s, hs⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
    apply infinite (p := p) (k := k)
    apply FiniteDimensional.of_surjective (g.toLinearMap.comp s)
    intro y
    obtain ⟨x, rfl⟩ := hg y
    refine ⟨u.rangeRestrict x, ?_⟩
    change g (s (u.rangeRestrict x)) = g x
    rw [← sub_eq_zero, ← map_sub]
    apply he
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hs (u.rangeRestrict x))
  | abelian A h =>
    intro H _ _ f g hg he
    obtain ⟨x, hx⟩ := hg (D k p)
    obtain ⟨y, hy⟩ := hg (Vgen k p)
    apply noncomm (k := k) (p := p)
    rw [← hx, ← hy, ← LieHom.map_lie]
    exact he _ (by rw [LieHom.map_lie, h.trivial])
  | extension A I _ _ hi hq => exact extend (I:=I) hi hq
  | directedUnion A ι S hd ht _ ih =>
    intro H _ _ f g hg he
    obtain ⟨x, hx⟩ := hg (D k p)
    obtain ⟨y, hy⟩ := hg (Vgen k p)
    have m (z : H) : ∃ i, f z ∈ S i :=
      (LieSubalgebra.mem_iSup_of_directed S hd).mp (by rw [ht]; trivial)
    obtain ⟨i, hi⟩ := m x
    obtain ⟨j, hj⟩ := m y
    obtain ⟨l, hl, hr⟩ := hd i j
    let B := (S l).comap f
    let u : B →ₗ⁅k⁆ S l := {
      toLinearMap := (f.toLinearMap.comp B.toSubmodule.subtype).codRestrict
        (S l).toSubmodule (fun x => x.property)
      map_lie' := fun {x y} => Subtype.ext (f.map_lie x y) }
    exact ih l B u (g.comp B.incl) (onto _ ⟨⟨x, hl hi⟩, hx⟩ ⟨⟨y, hr hj⟩, hy⟩)
      fun z hz => he z (congrArg Subtype.val hz)

end HopfAmenability.PSZ
