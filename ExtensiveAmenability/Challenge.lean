/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

-- Palomar compiles this file directly, without the options of lakefile.toml.
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false

/-!
# Extensive amenability of algebras: the lettered theorems

Independent statements of Proposition B, Theorems C-H and Corollary I of
Laurent Bartholdi, *On extensive amenability of algebras*, arXiv:2610.00364.
Theorem D (4), Theorems G and H, and Corollary I follow the December 23
revision for v2. See sections 5–8 of `ExtensiveAmenability/PROOFS.md`.

All definitions are given here or in Mathlib. Amenability is Elek's Følner
condition, with rational tolerances. The smash product `Sym(M) # A` enters only
through its action on `Sym(M)`, on which amenability of `Sym(M)` depends; as a
vector space it is `Sym(M) ⊗ A`. Extensive amenability of a `G`-set is stated as
the Følner form of the invariant-mean definition of Juschenko, Matte Bon, Monod
and de la Salle, and is compared with amenability of the affine lamp action used
in the manuscript.
-/

@[expose] public section

open Module TensorProduct

namespace ExtensiveAmenability

noncomputable section

universe u v w x

/-! ### Amenable modules -/

/-- **Elek's Følner condition** for a bilinear action `act` of `A` on `V`: for
every finite-dimensional `F ≤ A` and every `ε > 0` there is a finite-dimensional
`E ≤ V` with `dim (E + F E) < (1 + ε) dim E`, that is,
`dim ((E + F E) / E) < ε dim E`. The strict inequality excludes `E = 0`. -/
def Folner {k : Type u} {A : Type v} {V : Type w} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
    (act : A →ₗ[k] V →ₗ[k] V) : Prop :=
  ∀ F : Submodule k A, FiniteDimensional k F → ∀ ε : ℚ, 0 < ε →
    ∃ E : Submodule k V, FiniteDimensional k E ∧
      (finrank k ↥(E ⊔ Submodule.map₂ act F E) : ℚ) < (1 + ε) * finrank k E

/-- **Amenability** of a left module `V` over an associative `k`-algebra `A`. -/
def Amenable (k : Type u) (A : Type v) (V : Type w) [Field k]
    [Ring A] [Algebra k A] [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] : Prop :=
  Folner (Algebra.lsmul k k V : A →ₐ[k] Module.End k V).toLinearMap

/-- A Lie algebra is **amenable** if the regular module of its universal
enveloping algebra is amenable. -/
def LieAmenable (k : Type u) (L : Type v) [Field k] [LieRing L] [LieAlgebra k L] :
    Prop :=
  Amenable k (UniversalEnvelopingAlgebra k L) (UniversalEnvelopingAlgebra k L)

/-! ### Extensively amenable modules -/

section Symmetric

variable {k : Type u} {A : Type v} {M : Type w} [Field k]
variable [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]

/-- The action `(r # a) · s = r (a · s)` of `Sym(M) ⊗ A` on `Sym(M)`, for a given
action `ρ` of `A` on `Sym(M)`. -/
def smashAction (ρ : A →ₗ[k] SymmetricAlgebra k M →ₗ[k] SymmetricAlgebra k M) :
    SymmetricAlgebra k M ⊗[k] A →ₗ[k]
      SymmetricAlgebra k M →ₗ[k] SymmetricAlgebra k M :=
  TensorProduct.lift
    (((LinearMap.llcomp k (SymmetricAlgebra k M) (SymmetricAlgebra k M)
      (SymmetricAlgebra k M)) ∘ₗ LinearMap.mul k (SymmetricAlgebra k M)).compl₂ ρ)

variable [Coalgebra k A] [Coalgebra.IsCocomm k A]

/-- The **induced action** of a cocommutative coalgebra `A` on `Sym(M)`,
`a · (m₁ ⋯ mₙ) = ∑ (a₍₁₎ m₁) ⋯ (a₍ₙ₎ mₙ)` and `a · 1 = ε(a)`. The linear maps
`A → Sym(M)` form a commutative algebra under convolution, and `s ↦ (a ↦ a · s)`
is the algebra morphism extending `m ↦ (a ↦ a m)`. -/
def symAction (act : A →ₗ[k] M →ₗ[k] M) :
    A →ₗ[k] SymmetricAlgebra k M →ₗ[k] SymmetricAlgebra k M :=
  LinearMap.flip <|
    (WithConv.linearEquiv k (A →ₗ[k] SymmetricAlgebra k M)).toLinearMap ∘ₗ
      (SymmetricAlgebra.lift
        ((WithConv.linearEquiv k (A →ₗ[k] SymmetricAlgebra k M)).symm.toLinearMap ∘ₗ
          LinearMap.llcomp k A M (SymmetricAlgebra k M) (SymmetricAlgebra.ι k M) ∘ₗ
            act.flip)).toLinearMap

/-- Extensive amenability for a given action of the cocommutative coalgebra `A`:
`Sym(M)` is amenable under `Sym(M) # A`. -/
def ExtAmenableAct (act : A →ₗ[k] M →ₗ[k] M) : Prop :=
  Folner (smashAction (symAction act))

end Symmetric

/-- **Definition A.** A left module `M` over a cocommutative Hopf algebra `A` is
*extensively amenable* if `Sym(M)` is amenable as a `Sym(M) # A`-module. -/
def ExtAmenable (k : Type u) (A : Type v) (M : Type w) [Field k]
    [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] : Prop :=
  ExtAmenableAct (Algebra.lsmul k k M : A →ₐ[k] Module.End k M).toLinearMap

/-- Extensive amenability of a module `M` over a Lie algebra `L`, that is, of the
corresponding `U(L)`-module: `ρ` is the (unique) action of `U(L)` on `Sym(M)` for
which each `x ∈ L` acts by the derivation extending `m ↦ ⁅x, m⁆`. -/
def LieExtAmenable (k : Type u) (L : Type v) (M : Type w) [Field k]
    [LieRing L] [LieAlgebra k L] [AddCommGroup M] [Module k M]
    [LieRingModule L M] [LieModule k L M] : Prop :=
  ∃ ρ : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k (SymmetricAlgebra k M),
    (∀ (x : L) (m : M), ρ (UniversalEnvelopingAlgebra.ι k x)
      (SymmetricAlgebra.ι k M m) = SymmetricAlgebra.ι k M ⁅x, m⁆) ∧
    (∀ (x : L) (s t : SymmetricAlgebra k M),
      ρ (UniversalEnvelopingAlgebra.ι k x) (s * t) =
        ρ (UniversalEnvelopingAlgebra.ι k x) s * t +
          s * ρ (UniversalEnvelopingAlgebra.ι k x) t) ∧
    Folner (smashAction ρ.toLinearMap)

/-! ### Proposition B and Theorems C, D, E -/

section Hopf

variable {k : Type u} {A : Type v} [Field k]
variable [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]

/-- **Proposition B.** Locally finite modules are extensively amenable. -/
theorem propositionB {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M]
    (hM : ∀ V : Submodule k M, FiniteDimensional k V →
      ∃ W : Submodule A M, V ≤ W.restrictScalars k ∧ FiniteDimensional k W) :
    ExtAmenable k A M :=
  by sorry

/-- **Theorem C.** Nonzero extensively amenable modules are amenable. -/
theorem theoremC {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [Nontrivial M] (hM : ExtAmenable k A M) :
    Amenable k A M :=
  by sorry

/-- **Theorem D.** For a cocommutative Hopf algebra `A`, the following are
equivalent: `A` is amenable; every `A`-module (in the universe of `A`) is
extensively amenable; the regular module is extensively amenable. -/
theorem theoremD : List.TFAE
    [Amenable k A A,
     ∀ (M : Type v) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M],
       ExtAmenable k A M,
     ExtAmenable k A A] :=
  by sorry

/-- **Theorem D**, (1) ⇒ (2) without restriction on the universe of the module. -/
theorem theoremD_module {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (hA : Amenable k A A) : ExtAmenable k A M :=
  by sorry

/-- **Theorem E.** For an exact sequence `0 → M → N → P → 0`, the module `N` is
extensively amenable if and only if `M` and `P` are. -/
theorem theoremE {M : Type w} {N : Type w} {P : Type w}
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    (i : M →ₗ[A] N) (p : N →ₗ[A] P) (hi : Function.Injective i)
    (hip : Function.Exact i p) (hp : Function.Surjective p) :
    ExtAmenable k A N ↔ ExtAmenable k A M ∧ ExtAmenable k A P :=
  by sorry

end Hopf

/-! ### Theorem F: permutation modules -/

section Group

open scoped Classical in
/-- **Extensive amenability of a `G`-set** `X`, in Følner form: for all finite
`S ⊆ G` and `T ⊆ X` and all `ε > 0` there is a nonempty finite collection `C` of
finite subsets of `X`, moved by each `g ∈ S` in proportion at most `ε`, and all of
whose members but a proportion `ε` contain `T`. Equivalently, there is a
`G`-invariant mean on the finite subsets of `X` giving, for every finite `T`, full
weight to those that contain `T`. -/
def ExtAmenableAction (G : Type v) (X : Type w) [Group G] [MulAction G X] : Prop :=
  ∀ (S : Finset G) (T : Finset X) (ε : ℚ), 0 < ε → ∃ C : Finset (Finset X),
    C.Nonempty ∧
    (∀ g ∈ S, (((C.image fun B => B.image (g • ·)) \ C).card : ℚ) ≤ ε * C.card) ∧
    ((C.filter fun B => ¬ T ⊆ B).card : ℚ) ≤ ε * C.card

open scoped Classical in
/-- Amenability of the affine action of the lamp group `ℤ^(X) ⋊ G` on `ℤ^(X)`, in
Følner form; the element `(t, g)` acts by `y ↦ t + g y`. -/
def AffineLampAmenable (G : Type v) (X : Type w) [Group G] [MulAction G X] : Prop :=
  ∀ (S : Finset ((X →₀ ℤ) × G)) (ε : ℚ), 0 < ε → ∃ Y : Finset (X →₀ ℤ),
    Y.Nonempty ∧ ∀ s ∈ S,
      (((Y.image fun y => s.1 + y.mapDomain (s.2 • ·)) \ Y).card : ℚ) ≤ ε * Y.card

/-- **Theorem F.** Over every field `k`, the permutation `k[G]`-module `k[X]` is
extensively amenable if and only if the `G`-set `X` is; both conditions are
moreover equivalent to amenability of the affine action of `ℤ^(X) ⋊ G`. -/
theorem theoremF (k : Type u) [Field k] (G : Type v) (X : Type w) [Group G]
    [MulAction G X] : List.TFAE
    [ExtAmenableAct (Representation.ofMulAction k G X).asAlgebraHom.toLinearMap,
     ExtAmenableAction G X,
     AffineLampAmenable G X] :=
  by sorry

end Group

/-! ### Theorem G: cocycles of Lie algebras -/

section Lie

variable {k : Type u} {L : Type v} [Field k] [LieRing L] [LieAlgebra k L]

/-- **Theorem G.** If a cocycle `b` with values in an extensively amenable
`L`-module has an amenable kernel `K`, then `L` is amenable. -/
theorem theoremG {M : Type w} [AddCommGroup M] [Module k M]
    [LieRingModule L M] [LieModule k L M] (hM : LieExtAmenable k L M)
    (b : L →ₗ[k] M) (hb : ∀ x y : L, b ⁅x, y⁆ = ⁅x, b y⁆ - ⁅y, b x⁆)
    (K : LieSubalgebra k L) (hK : ∀ x : L, x ∈ K ↔ b x = 0)
    (hKa : LieAmenable k K) : LieAmenable k L :=
  by sorry

/-- **Theorem D (4).** A Lie algebra is amenable if and only if its adjoint module
is extensively amenable. -/
theorem theoremD_adjoint : LieAmenable k L ↔ LieExtAmenable k L L :=
  by sorry

end Lie

/-! ### Theorem H and Corollary I -/

section Growth

variable (k : Type u) [Field k]

/-- The Lie balls of a subspace: `F`, then `B + [F, B]` for the previous ball `B`. -/
def lieBall {L : Type v} [LieRing L] [LieAlgebra k L] (F : Submodule k L) :
    ℕ → Submodule k L
  | 0 => F
  | n + 1 => lieBall F n ⊔
      Submodule.map₂ (LieModule.toEnd k L L : L →ₗ[k] Module.End k L) F (lieBall F n)

/-- `L` has **subexponential growth**: for every finite-dimensional `F ≤ L` and
every `q > 1`, the dimensions of the balls of `F` are bounded by a multiple of `qⁿ`. -/
def SubexponentialGrowth (L : Type v) [LieRing L] [LieAlgebra k L] : Prop :=
  ∀ F : Submodule k L, FiniteDimensional k F → ∀ q : ℚ, 1 < q →
    ∃ C : ℚ, ∀ n : ℕ, (finrank k (lieBall k F n) : ℚ) ≤ C * q ^ n

/-- `L` is generated by a finite-dimensional subspace whose balls have dimension at
least `qⁿ` for some `q > 1` and all large `n`: `L` is **finitely generated of
exponential growth**. -/
def FinitelyGeneratedExponentialGrowth (L : Type v) [LieRing L] [LieAlgebra k L] :
    Prop :=
  ∃ F : Submodule k L, FiniteDimensional k F ∧
    LieSubalgebra.lieSpan k L (F : Set L) = ⊤ ∧
    ∃ q : ℚ, 1 < q ∧ ∃ N : ℕ, ∀ n ≥ N, q ^ n ≤ (finrank k (lieBall k F n) : ℚ)

/-- The smallest isomorphism-invariant class of Lie algebras that contains `P` and
is closed under subalgebras, quotients, extensions and directed unions. -/
inductive LieClosure (P : ∀ (L : Type u) [LieRing L] [LieAlgebra k L], Prop) :
    ∀ (L : Type u) [LieRing L] [LieAlgebra k L], Prop
  | base (L : Type u) [LieRing L] [LieAlgebra k L] (h : P L) : LieClosure P L
  | equiv (L L' : Type u) [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra k L']
      (e : L ≃ₗ⁅k⁆ L') (h : LieClosure P L) : LieClosure P L'
  | subalgebra (L : Type u) [LieRing L] [LieAlgebra k L] (S : LieSubalgebra k L)
      (h : LieClosure P L) : LieClosure P S
  | quotient (L : Type u) [LieRing L] [LieAlgebra k L] (I : LieIdeal k L)
      (h : LieClosure P L) : LieClosure P (L ⧸ I)
  | extension (L : Type u) [LieRing L] [LieAlgebra k L] (I : LieIdeal k L)
      (hI : LieClosure P I) (hQ : LieClosure P (L ⧸ I)) : LieClosure P L
  | directedUnion (L : Type u) [LieRing L] [LieAlgebra k L] (ι : Type u) [Nonempty ι]
      (S : ι → LieSubalgebra k L) (hdir : Directed (· ≤ ·) S) (hsup : ⨆ i, S i = ⊤)
      (h : ∀ i, LieClosure P (S i)) : LieClosure P L

/-- `EL`: the closure of the abelian and the finite-dimensional Lie algebras. -/
def EL (L : Type u) [LieRing L] [LieAlgebra k L] : Prop :=
  LieClosure k (fun L _ _ => IsLieAbelian L ∨ FiniteDimensional k L) L

/-- `SL`: the closure of the Lie algebras of subexponential growth. -/
def SL (L : Type u) [LieRing L] [LieAlgebra k L] : Prop :=
  LieClosure k (fun L _ _ => SubexponentialGrowth k L) L

/-- **Theorem H.** Over every field there is a finitely generated simple amenable
Lie algebra of exponential growth. -/
theorem theoremH : ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra k L),
    LieAlgebra.IsSimple k L ∧ LieAmenable k L ∧
      FinitelyGeneratedExponentialGrowth k L :=
  by sorry

/-- **Corollary I**, the inclusion `EL ⊆ SL`. -/
theorem corollaryI_EL_le_SL (L : Type u) [LieRing L] [LieAlgebra k L]
    (hL : EL k L) : SL k L :=
  by sorry

/-- **Corollary I**, strictness of `EL ⊆ SL`, over every field. -/
theorem corollaryI_EL_ne_SL :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra k L), SL k L ∧ ¬ EL k L :=
  by sorry

/-- **Corollary I**, the inclusion `SL ⊆ AL` in the class of amenable algebras. -/
theorem corollaryI_SL_le_AL (L : Type u) [LieRing L] [LieAlgebra k L]
    (hL : SL k L) : LieAmenable k L :=
  by sorry

/-- **Corollary I**, strictness of `SL ⊆ AL`, over every field. -/
theorem corollaryI_SL_ne_AL :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra k L), LieAmenable k L ∧ ¬ SL k L :=
  by sorry

end Growth

end

end ExtensiveAmenability
