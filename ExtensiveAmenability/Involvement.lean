/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.UpperGrowth
public import Mathlib.Algebra.Lie.Prod

/-! # Excluding finitely generated simple subquotients from a Lie closure -/

@[expose] public section

namespace ExtensiveAmenability.Involvement
noncomputable section

open HopfAmenability LieSubalgebra Module

universe u
variable {k Q L : Type u} [Field k] [LieRing Q] [LieAlgebra k Q] [LieRing L] [LieAlgebra k L]

/-- A pair of maps with nested kernels presents a quotient of the image of the first map. -/
def Avoid (k Q L : Type u) [Field k] [LieRing Q] [LieAlgebra k Q] [LieRing L]
    [LieAlgebra k L] : Prop :=
  ∀ (H : Type u) [LieRing H] [LieAlgebra k H] (f : H →ₗ⁅k⁆ L) (g : H →ₗ⁅k⁆ Q),
    Function.Surjective g → (∀ x, f x = 0 → g x = 0) → False

theorem quotient (h : Avoid k Q L) (I : LieIdeal k L) : Avoid k Q (L ⧸ I) := by
  intro H _ _ f g hg he
  let p := LieIdeal.quotientMkLieHom I
  let T : LieSubalgebra k (H × L) := {
    carrier := {x | f x.1 = p x.2}
    zero_mem' := (map_zero f).trans (map_zero p).symm
    add_mem' := by
      intro x y hx hy
      change f (x.1+y.1) = p (x.2+y.2)
      rw [map_add, map_add, show f x.1 = p x.2 from hx, show f y.1 = p y.2 from hy]
    smul_mem' := by
      intro r x hx
      change f (r • x.1) = p (r • x.2)
      rw [map_smul, map_smul, show f x.1 = p x.2 from hx]
    lie_mem' := by
      intro x y hx hy
      change f ⁅x.1,y.1⁆ = p ⁅x.2,y.2⁆
      rw [LieHom.map_lie, LieHom.map_lie, show f x.1 = p x.2 from hx,
        show f y.1 = p y.2 from hy] }
  apply h T ((LieHom.snd k H L).comp T.incl) (g.comp ((LieHom.fst k H L).comp T.incl))
  · intro y
    obtain ⟨x,rfl⟩ := hg y
    obtain ⟨z,hz⟩ := LieIdeal.quotientMkLieHom_surjective I (f x)
    exact ⟨⟨(x,z),hz.symm⟩,rfl⟩
  · intro x hx
    apply he x.val.1
    exact (show f x.val.1 = p x.val.2 from x.property).trans
      ((congrArg p (show x.val.2 = 0 from hx)).trans (map_zero p))

theorem extension (hs : LieAlgebra.IsSimple k Q) (I : LieIdeal k L)
    (hi : Avoid k Q I) (hq : Avoid k Q (L ⧸ I)) : Avoid k Q L := by
  intro H _ _ f g hg he
  let J := I.comap f
  rcases hs.eq_bot_or_eq_top (J.map g) with h | h
  · apply hq H ((LieIdeal.quotientMkLieHom I).comp f) g hg
    intro x hx
    have hx' : x ∈ J := (show f x ∈ I from LieSubmodule.Quotient.mk_eq_zero'.mp hx)
    have : g x ∈ J.map g := LieIdeal.mem_map hx'
    rw [h] at this
    exact this
  · let u : J →ₗ⁅k⁆ I := {
      toLinearMap := (f.toLinearMap.comp J.toSubmodule.subtype).codRestrict
        I.toSubmodule (fun x => x.property)
      map_lie' := fun {x y} => Subtype.ext (f.map_lie x y) }
    apply hi J u (g.comp J.toLieSubalgebra.incl)
    · intro y
      exact LieIdeal.mem_map_of_surjective hg (show y ∈ J.map g by rw [h]; trivial)
    · intro x hx
      exact he x (congrArg Subtype.val hx)

theorem directed {ι : Type u} [Nonempty ι] (S : ι → LieSubalgebra k L)
    (hd : Directed (· ≤ ·) S) (ht : iSup S = ⊤) (ha : ∀ i, Avoid k Q (S i))
    (E : Submodule k Q) [FiniteDimensional k E] (hE : lieSpan k Q E = ⊤) :
    Avoid k Q L := by
  classical
  intro H _ _ f g hg he
  obtain ⟨D,hD,rfl⟩ := MatrixLie.lift_space k g hg E
  obtain ⟨t,ht'⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite k D)
  obtain ⟨i,hi⟩ := exists_directed_member_containing_finset S hd (t.image f)
    (fun x _ => (LieSubalgebra.mem_iSup_of_directed S hd).mp (by rw [ht]; trivial))
  let T := (S i).comap f
  have hT : D ≤ T.toSubmodule := by
    rw [← ht']
    exact Submodule.span_le.mpr fun x hx => hi _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  let u : T →ₗ⁅k⁆ S i := {
    toLinearMap := (f.toLinearMap.comp T.toSubmodule.subtype).codRestrict
      (S i).toSubmodule (fun x => x.property)
    map_lie' := fun {x y} => Subtype.ext (f.map_lie x y) }
  let v := g.comp T.incl
  apply ha i T u v
  · have h : lieSpan k Q (D.map g.toLinearMap : Set Q) ≤ v.range := by
      apply lieSpan_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hT hx⟩,rfl⟩
    rw [hE] at h
    exact fun y => h (show y ∈ (⊤ : LieSubalgebra k Q) from trivial)
  · exact fun x hx => he x (congrArg Subtype.val hx)

theorem excludes (hs : LieAlgebra.IsSimple k Q) (E : Submodule k Q)
    [FiniteDimensional k E] (hE : lieSpan k Q E = ⊤)
    (P : ∀ (L : Type u) [LieRing L] [LieAlgebra k L], Prop)
    (ha : ∀ (L : Type u) [LieRing L] [LieAlgebra k L], P L → Avoid k Q L) :
    ¬LieClosure k P Q := by
  suffices ∀ (L : Type u) [LieRing L] [LieAlgebra k L], LieClosure k P L → Avoid k Q L from
    fun h => this Q h Q LieHom.id LieHom.id Function.surjective_id (fun _ hx => hx)
  intro L _ _ h
  induction h with
  | base L h => exact ha L h
  | equiv L L' e _ ih =>
    intro H _ _ f g hg he
    exact ih H (e.symm.toLieHom.comp f) g hg fun x hx =>
      he x (e.symm.injective (hx.trans (map_zero e.symm).symm))
  | subalgebra L S _ ih =>
    intro H _ _ f g hg he
    exact ih H (S.incl.comp f) g hg fun x hx => he x (Subtype.ext hx)
  | quotient L I _ ih => exact quotient ih I
  | extension L I _ _ hi hq => exact extension hs I hi hq
  | directedUnion L ι S hd ht _ ih => exact directed S hd ht ih E hE


theorem factors {H : Type u} [LieRing H] [LieAlgebra k H]
    (f : H →ₗ⁅k⁆ L) (g : H →ₗ⁅k⁆ Q) (he : ∀ x, f x = 0 → g x = 0) :
    ∃ p : L →ₗ[k] Q, p.comp f.toLinearMap = g.toLinearMap := by
  let u := f.toLinearMap
  obtain ⟨s,hs⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  obtain ⟨r,hr⟩ := u.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr u.range.subtype_injective)
  refine ⟨g.toLinearMap.comp (s.comp r), ?_⟩
  apply LinearMap.ext
  intro x
  have hx : r (f x) = u.rangeRestrict x := DFunLike.congr_fun hr (u.rangeRestrict x)
  have hy : f (s (u.rangeRestrict x)) = f x :=
    congrArg Subtype.val (DFunLike.congr_fun hs (u.rangeRestrict x))
  change g (s (r (f x))) = g x
  rw [hx, ← sub_eq_zero, ← map_sub]
  exact he _ (by rw [map_sub, hy, sub_self])

theorem outside_EL (hs : LieAlgebra.IsSimple k Q) (E : Submodule k Q)
    [FiniteDimensional k E] (hE : lieSpan k Q E = ⊤) (hi : ¬FiniteDimensional k Q) :
    ¬EL k Q := by
  apply excludes hs E hE
  intro L _ _ h H _ _ f g hg he
  rcases h with h | h
  · apply hs.non_abelian
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := hg x
    obtain ⟨y,rfl⟩ := hg y
    rw [← LieHom.map_lie]
    exact he _ (by rw [LieHom.map_lie, h.trivial])
  · obtain ⟨p,hp⟩ := factors f g he
    apply hi
    apply FiniteDimensional.of_surjective p
    intro y
    obtain ⟨x,rfl⟩ := hg y
    exact ⟨f x, DFunLike.congr_fun hp x⟩

theorem descends (h : SubexponentialGrowth k L)
    {H : Type u} [LieRing H] [LieAlgebra k H] (f : H →ₗ⁅k⁆ L) (g : H →ₗ⁅k⁆ Q)
    (hg : Function.Surjective g) (he : ∀ x, f x = 0 → g x = 0) :
    SubexponentialGrowth k Q := by
  intro E hE q hq
  obtain ⟨p,hp⟩ := factors f g he
  obtain ⟨D,hD,rfl⟩ := MatrixLie.lift_space k g hg E
  obtain ⟨C,hC⟩ := h (D.map f.toLinearMap) (by infer_instance) q hq
  refine ⟨C,fun n => ?_⟩
  have hfd : FiniteDimensional k (lieBall k D n) := by
    rw [Hierarchy.ball_eq]
    exact finiteDimensional_lieGrowthBall k D _
  have hn := hC n
  rw [← Hierarchy.map_ball] at hn
  rw [← Hierarchy.map_ball, ← hp, Submodule.map_comp]
  exact (Nat.cast_le.mpr (Submodule.finrank_map_le _ _)).trans hn




theorem outside_SL (hs : LieAlgebra.IsSimple k Q) (he : FinitelyGeneratedExponentialGrowth k Q) :
    ¬SL k Q := by
  obtain ⟨E,hE,ht,q,hq,N,hN⟩ := he
  apply excludes hs E ht
  intro L _ _ h H _ _ f g hg hk
  let r := (1+q)/2
  have hr : 1 < r := by unfold r; linarith
  have hqr : 1 < q/r := (one_lt_div (by linarith)).mpr (by unfold r; linarith)
  obtain ⟨C,hC⟩ := descends h f g hg hk E hE r hr
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hqr
  have hlt := hn.trans_le (pow_le_pow_right₀ hqr.le (Nat.le_add_right n N))
  rw [div_pow, lt_div_iff₀ (by positivity)] at hlt
  exact (not_lt_of_ge ((hN (n+N) (by omega)).trans (hC _))) hlt

open MatrixLie Words

theorem strict_elementary (k : Type u) [Field k] :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra k L), SL k L ∧ ¬ EL k L := by
  let : FiniteDimensional k (F k linear) := finite_F k linear
  exact ⟨model k linear, inferInstance, inferInstance,
    LieClosure.base _ (linear_subexp k),
    outside_EL (model_simple k linear linear_toeplitz linear_aperiodic)
      (F k linear) (generates_F k linear) (infinite_model k linear)⟩


end
end ExtensiveAmenability.Involvement
