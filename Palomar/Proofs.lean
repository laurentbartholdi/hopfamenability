/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.TheoremG

/-! # Proofs -/

@[expose] public section

namespace HopfAmenability
universe u v w
variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]
/-- Relative PBW supplies subalgebra descent without the external Hopf projectivity input. -/
theorem palomar_lie_descent {Q : Type w} [LieRing Q] [LieAlgebra k Q]
    (f : L →ₗ⁅k⁆ Q) (hf : Function.Injective f)
    (hQ : IsAmenableLieAlgebra (k := k) (L := Q)) :
    IsAmenableLieAlgebra (k := k) (L := L) :=
  isAmenableLieAlgebra_of_injective_of_iota_injective f hf
    UniversalEnvelopingAlgebra.iota_injective
    UniversalEnvelopingAlgebra.iota_injective hQ
end HopfAmenability
