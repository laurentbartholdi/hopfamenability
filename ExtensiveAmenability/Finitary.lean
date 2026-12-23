/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.CutKernel

/-! # Amenability of the matrix Lie algebra

The finitary matrix units form an extensively amenable module by
`Finitary.extensive`. The half-line cocycle has locally finite-dimensional
kernel by `Finitary.locally_finite`. Applying Theorem G and passing to the
projective elementary Lie algebra gives `Finitary.amenable`.
-/
