/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SplitPBW
public import ExtensiveAmenability.OrbitFiltration
public import ExtensiveAmenability.LieModules
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Leading terms in the twisted orbit of the unit -/

@[expose] public section
open HopfAmenability Module Polynomial
namespace ExtensiveAmenability.Orbit
noncomputable section

variable {k L M V α β : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
variable [LieRing V] [LieAlgebra k V] {K : LieSubalgebra k L}
local notation "U" => UniversalEnvelopingAlgebra k L
local notation "S" => SymmetricAlgebra k M
local notation "ιL" => UniversalEnvelopingAlgebra.ι k (L := L)
local notation "ιM" => SymmetricAlgebra.ι k M


local notation "D" => layers k k M

theorem mul_layer (m : M) {n : ℕ} {s : S} (hs : s ∈ D n) :
    ιM m * s ∈ D (n + 1) := by
  induction hs using Submodule.span_induction with
  | mem s h =>
    obtain ⟨l,h,rfl⟩ := h
    exact Submodule.subset_span ⟨m :: l, Nat.succ_lt_succ h, rfl⟩
  | zero => simp
  | add x y _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul a x _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem deriv_one (x : L) : lieSymAction (ιL x) (1 : S) = 0 := by
  have h := lieSymAction_mul (k := k) x (1 : S) 1
  rw [one_mul, mul_one, one_mul] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem deriv_word (x : L) (l : List M) :
    lieSymAction (ιL x) (word k l) ∈ D (l.length + 1) := by
  induction l with
  | nil => rw [word_nil, deriv_one]; exact Submodule.zero_mem _
  | cons a l ih =>
    rw [word_cons, lieSymAction_mul, lieSymAction_ι]
    exact Submodule.add_mem _ (Submodule.subset_span
      ⟨⁅x, a⁆ :: l, Nat.lt_succ_self _, rfl⟩) (mul_layer a ih)

theorem deriv_layer (x : L) {n : ℕ} {s : S} (hs : s ∈ D n) :
    lieSymAction (ιL x) s ∈ D n := by
  induction hs using Submodule.span_induction with
  | mem s h =>
    obtain ⟨l,h,rfl⟩ := h
    exact layers_mono h (deriv_word x l)
  | zero => simp
  | add x y _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a x _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

def scale (p : M →ₗ[k] V) : S →ₐ[k] (SymmetricAlgebra k V)[X] :=
  SymmetricAlgebra.lift ((LinearMap.mul k ((SymmetricAlgebra k V)[X]) X).comp
    ((CAlgHom (R := k) (A := SymmetricAlgebra k V)).toLinearMap.comp
      ((SymmetricAlgebra.ι k V).comp p)))

theorem scale_word (p : M →ₗ[k] V) (l : List M) :
    scale p (word k l) = C (word k (l.map p)) * X ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [word_cons, map_mul, ih, scale, SymmetricAlgebra.lift_ι_apply]
    change X * C (SymmetricAlgebra.ι k V (p a)) * _ = _
    rw [List.map_cons, word_cons, List.length_cons, map_mul, pow_succ]
    ring

def topTerm (p : M →ₗ[k] V) (n : ℕ) : S →ₗ[k] SymmetricAlgebra k V :=
  ((lcoeff _ n).restrictScalars k).comp (scale p).toLinearMap

theorem topTerm_word (p : M →ₗ[k] V) (n : ℕ) (l : List M) :
    topTerm p n (word k l) = if n = l.length then word k (l.map p) else 0 := by
  change (scale p (word k l)).coeff n = _
  rw [scale_word, coeff_C_mul_X_pow]

theorem topTerm_zero (p : M →ₗ[k] V) {n : ℕ} {s : S} (hs : s ∈ D n) :
    topTerm p n s = 0 := by
  induction hs using Submodule.span_induction with
  | mem s h =>
    obtain ⟨l,h,rfl⟩ := h
    rw [topTerm_word, ite_eq_right h.ne']
  | zero => simp
  | add x y _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul a x _ ha => rw [map_smul, ha, smul_zero]


open UniversalEnvelopingAlgebra
variable [LinearOrder α] [LinearOrder β]

def exponent (l : List β) : β →₀ ℕ := (l.map fun i => Finsupp.single i 1).sum

theorem exponent_count (l : List β) (a : β) : exponent l a = l.count a := by
  induction l with
  | nil => simp [exponent]
  | cons i l ih =>
    change (Finsupp.single i 1 + exponent l : β →₀ ℕ) a = _
    simp [ih, List.count_cons, Finsupp.single_apply, add_comm]

theorem exp_inj {u v : PBWWord β} (h : exponent u.val = exponent v.val) : u = v := by
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) u.property v.property
  rw [List.perm_iff_count]
  intro a
  rw [← exponent_count, ← exponent_count, h]

omit [LinearOrder β] in
theorem word_basis (e : Basis β k V) (l : List β) :
    word k (l.map e) = e.symmetricAlgebra (exponent l) := by
  have he (d : β →₀ ℕ) : e.symmetricAlgebra d =
      (SymmetricAlgebra.equivMvPolynomial e).symm (MvPolynomial.monomial d 1) := by
    simp [Basis.symmetricAlgebra, MvPolynomial.coe_basisMonomials]
  induction l with
  | nil => simp [he, exponent, ← MvPolynomial.C_apply]
  | cons i l ih =>
    rw [List.map_cons, word_cons, ih, he, he, ← SymmetricAlgebra.equivMvPolynomial_symm_X,
      ← map_mul]
    change (SymmetricAlgebra.equivMvPolynomial e).symm
      (MvPolynomial.monomial (Finsupp.single i 1) 1 * _) = _
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rfl

variable [Module (UniversalEnvelopingAlgebra k L) (SymmetricAlgebra k M)]
  [IsScalarTower k (UniversalEnvelopingAlgebra k L) (SymmetricAlgebra k M)]
variable (b : L →ₗ[k] M)
    (hs : ∀ x : L, ∀ s : SymmetricAlgebra k M, UniversalEnvelopingAlgebra.ι k x • s =
      SymmetricAlgebra.ι k M (b x) * s + lieSymAction (UniversalEnvelopingAlgebra.ι k x) s)

include hs in
omit [LinearOrder β] [IsScalarTower k U S] in
theorem leading (x : β → L) (l : List β) :
    ((l.map fun i => ιL (x i)).prod • (1 : S)) - word k (l.map (b ∘ x)) ∈ D l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    let s := (l.map fun j => ιL (x j)).prod • (1 : S)
    let t := word k (l.map (b ∘ x))
    have ht : t ∈ D (l.length + 1) :=
      Submodule.subset_span ⟨l.map (b ∘ x), by rw [List.length_map]; omega, rfl⟩
    have hu : s ∈ D (l.length + 1) := by
      have hst : s - t ∈ D (l.length + 1) :=
        layers_mono (k := k) (H := k) (M := M) (Nat.le_succ l.length) ih
      simpa only [sub_add_cancel] using Submodule.add_mem _ hst ht
    rw [List.map_cons, List.prod_cons, mul_smul, hs, List.map_cons, word_cons,
      List.length_cons]
    change ιM (b (x i)) * s + lieSymAction (ιL (x i)) s - ιM (b (x i)) * t ∈ _
    rw [add_sub_right_comm, ← mul_sub]
    exact Submodule.add_mem _ (mul_layer (b (x i)) ih) (deriv_layer (x i) hu)



theorem independent_by_degree {W T : Type*} [AddCommGroup W] [Module k W]
    [AddCommGroup T] [Module k T] {ι : Type*} (v : ι → W) (d : ι → ℕ)
    (f : ℕ → W →ₗ[k] T) (w : ι → T) (hw : LinearIndependent k w)
    (hf : ∀ i n, d i ≤ n → f n (v i) = if n = d i then w i else 0) :
    LinearIndependent k v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra h
  let t := s.filter (fun j => g j ≠ 0)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image t d ⟨i, Finset.mem_filter.mpr ⟨hi,h⟩⟩
  have hz : ∑ a ∈ t, g a • v a = 0 := by
    rw [← hg]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hna
    have : g a = 0 := by simpa [t, ha] using hna
    rw [this, zero_smul]
  have he := congrArg (f (d j)) hz
  rw [map_sum, map_zero] at he
  have he' : ∑ a ∈ t, (if d j = d a then g a else 0) • w a = 0 := by
    refine (Finset.sum_congr rfl ?_).trans he
    intro a ha
    rw [map_smul, hf a _ (hmax a ha)]
    split <;> simp
  exact (Finset.mem_filter.mp hj).2 (by
    simpa using linearIndependent_iff'.mp hw t (fun a => if d j = d a then g a else 0) he' j hj)

variable (I : Split K V) (e : Basis β k V) (a : Basis α k K)

omit [LieRingModule L M] [LieModule k L M] [Module U S] [IsScalarTower k U S] in
theorem split_inj (hK : ∀ x : L, x ∈ K ↔ b x = 0) :
    Function.Injective (b.comp I.left) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  let y : K := ⟨I.left v, (hK _).mpr hv⟩
  have h : (v, (0 : K)) = (0, y) := I.quotientProdEquiv.injective (I.right y).symm
  exact congrArg Prod.fst h

theorem lifted (u : PBWWord β) :
    I.liftedQuotientMonomial e a u =
      (u.val.map fun i => ιL (I.left (e i))).prod := by
  simp only [Split.liftedQuotientMonomial, pbwMonomial, List.map_map, Function.comp_def,
    Split.extensionBasisLex_apply_inl]

include hs in
omit [IsScalarTower k U S] in
theorem orbit_injective (hK : ∀ x : L, x ∈ K ↔ b x = 0)
    (j : UniversalEnvelopingAlgebra k V →ₗ[k] S)
    (hj : ∀ q, j q = I.ueaLinearSection e a q • (1 : S)) : Function.Injective j := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr (split_inj b I hK))
  let E := orderedMonomialBasis e
  have hj' : j = E.constr k (j ∘ E) := by
    apply E.ext
    intro i
    rw [Basis.constr_basis]
    rfl
  rw [hj']
  apply E.injective_constr_of_linearIndependent
  refine independent_by_degree _ (fun u : PBWWord β => u.val.length) (topTerm p)
    (fun u => e.symmetricAlgebra (exponent u.val))
    (e.symmetricAlgebra.linearIndependent.comp _ (fun _ _ => exp_inj)) ?_
  intro u n hn
  simp only [Function.comp_apply, E, orderedMonomialBasis_apply, hj,
    Split.ueaLinearSection_orderedMonomial, lifted]
  let x : β → L := fun i => I.left (e i)
  have ht := topTerm_zero p (layers_mono (k := k) (H := k) (M := M) hn
    (leading b hs x u.val))
  rw [map_sub, sub_eq_zero, topTerm_word, List.length_map, List.map_map] at ht
  have he : p ∘ (b ∘ x) = ⇑e := funext fun i => DFunLike.congr_fun hp (e i)
  rw [he, word_basis] at ht
  exact ht

end
end ExtensiveAmenability.Orbit
