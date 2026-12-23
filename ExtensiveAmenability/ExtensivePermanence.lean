/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.ExtensiveExactSequence

/-! # Permanence properties of extensive amenability -/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k A M N : Type*} [Field k]
variable [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- Extensive amenability passes to every invariant subspace. -/
theorem IsExtensivelyAmenableModule.submodule
    (hM : IsExtensivelyAmenableModule (k := k) (A := A) (M := M)) (V : Submodule A M) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := V) := by
  apply (isExtensivelyAmenable_exact_iff (V.subtype.restrictScalars k) (V.mkQ.restrictScalars k)
    (fun a v => V.subtype.map_smul a v) (fun a m => V.mkQ.map_smul a m)
    V.subtype_injective V.mkQ_surjective ?_).mp hM |>.1
  ext m
  change (∃ v : V, (v : M) = m) ↔ V.mkQ m = 0
  rw [← LinearMap.mem_ker, V.ker_mkQ]
  exact ⟨fun ⟨v, h⟩ => h ▸ v.2, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩

/-- Extensive amenability passes through every equivariant injection. -/
theorem IsExtensivelyAmenableModule.of_injective
    (hN : IsExtensivelyAmenableModule (k := k) (A := A) (M := N))
    (f : M →ₗ[k] N) (hf : ∀ (a : A) m, f (a • m) = a • f m)
    (hinj : Function.Injective f) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) := by
  let g : M →ₗ[A] N := {
    toFun := f
    map_add' := f.map_add
    map_smul' := hf }
  let e := (LinearEquiv.ofInjective g hinj).restrictScalars k
  exact (isExtensivelyAmenableModule_iff_of_equiv e
    (fun a m => (LinearEquiv.ofInjective g hinj).map_smul a m)).mpr (hN.submodule g.range)

/-- A direct product of two modules is extensively amenable exactly when
both factors are, including zero factors. -/
theorem isExtensivelyAmenable_prod_iff :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M × N) ↔
      IsExtensivelyAmenableModule (k := k) (A := A) (M := M) ∧
        IsExtensivelyAmenableModule (k := k) (A := A) (M := N) := by
  apply isExtensivelyAmenable_exact_iff (LinearMap.inl k M N) (LinearMap.snd k M N)
    (fun a m => by simp) (fun _ _ => rfl)
    (fun _ _ h => congrArg Prod.fst h) (fun n => ⟨(0, n), rfl⟩)
  ext x
  change (∃ m, (m, (0 : N)) = x) ↔ x.2 = 0
  exact ⟨fun ⟨m, h⟩ => (congrArg Prod.snd h).symm,
    fun h => ⟨x.1, Prod.ext rfl h.symm⟩⟩

end

end HopfAmenability
