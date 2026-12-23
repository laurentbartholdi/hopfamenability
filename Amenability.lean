/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.TheoremA
import Amenability.TheoremB
import Amenability.TheoremC
import Amenability.TheoremD
import Amenability.TheoremE
import Amenability.TheoremF
import Amenability.TheoremG
import Amenability.TheoremH
import Amenability.TheoremI
import Amenability.TheoremJ
import Amenability.GroupPermanence
import Amenability.GroupCleftExactSequence
import Amenability.OrdinaryHopfModuleAmenability
import Amenability.SymmetricLocalFiniteness
import Amenability.ExtensiveImpliesAmenable
import Amenability.ExtensiveAmenableHopfAlgebra
import Amenability.ExtensiveQuotient
import Amenability.ExtensiveExtension
import Amenability.ExtensivePermanence
import Amenability.NonamenableEngel

/-!
# Amenability

Compile-time documentation and checks for the manuscript's main theorems.
-/

/- Theorem A: coalgebraic amenability is equivalent to algebraic amenability,
with the sharper non-increasing expansion-ratio rounding theorem. -/
#check HopfAmenability.exists_finiteSubcoalgebra_expansion_ratio_le
#check HopfAmenability.isAmenableHopfModuleCoalgebra_iff_hasActionFolnerSubspaces

/- Theorem B: amenability descends through surjective equivariant counital
coalgebra quotients. -/
#check HopfAmenability.IsAmenableHopfModuleCoalgebra.of_surjective_coalgHom

/- Theorem C: a cocommutative Hopf algebra is amenable exactly when all its
nonzero module coalgebras are amenable. -/
#check HopfAmenability.isAmenableHopfAlgebra_iff_all_nonzero_moduleCoalgebras

/- Extensive-amenability article, Lemma 1.1 and Corollary 1.2: tensor-factor
extraction holds for ordinary modules, and a cocommutative Hopf algebra is
amenable exactly when every nonzero ordinary module is amenable. -/
#check HopfAmenability.IsAlgebraicallyAmenableModule.tensorFactor
#check HopfAmenability.isAlgebraicallyAmenableModule_of_isAmenableHopfAlgebra
#check HopfAmenability.isAmenableHopfAlgebra_iff_all_nonzero_modules

/- Extensive-amenability article, Definition A and Proposition B: use the
concrete symmetric smash product; every locally finite module is extensively
amenable, including finite-dimensional modules and the zero module. -/
#check HopfAmenability.IsExtensivelyAmenableModule
#check HopfAmenability.isExtensivelyAmenable_of_locallyFinite
#check HopfAmenability.isExtensivelyAmenable_of_finiteDimensional
#check HopfAmenability.isExtensivelyAmenableModule_of_subsingleton

/- Extensive-amenability article, Theorem C: every nonzero extensively
amenable module is ordinarily amenable, in every characteristic. -/
#check HopfAmenability.IsExtensivelyAmenableModule.isAmenable

/- Extensive-amenability article, Theorem D: every module over an amenable
cocommutative Hopf algebra is extensively amenable, including its regular module. -/
#check HopfAmenability.isExtensivelyAmenable_of_amenableHopfAlgebra
#check HopfAmenability.isExtensivelyAmenable_regular_of_amenableHopfAlgebra

/- Extensive-amenability article, quotient part of Corollary 3.2:
extensive amenability descends through every equivariant surjection. -/
#check HopfAmenability.IsExtensivelyAmenableModule.of_surjective
#check HopfAmenability.IsExtensivelyAmenableModule.quotient
#check HopfAmenability.isExtensivelyAmenableModule_iff_of_equiv

/- Extensive-amenability article, Lemma 1.3 and the extension direction of
Theorem E: coalgebra normal-basis induction applies to ordinary modules,
and extensive amenability is preserved by arbitrary nonsplit extensions. -/
#check HopfAmenability.NormalBasisModule.isAlgebraicallyAmenableModule
#check HopfAmenability.isExtensivelyAmenable_of_shortExact

/- Extensive-amenability article, Theorem E and Corollary 3.2: an arbitrary
short exact sequence has extensively amenable middle term iff both ends do;
in particular, submodules and finite direct sums preserve extensive amenability. -/
#check HopfAmenability.isExtensivelyAmenable_exact_iff
#check HopfAmenability.IsExtensivelyAmenableModule.submodule
#check HopfAmenability.IsExtensivelyAmenableModule.of_injective
#check HopfAmenability.isExtensivelyAmenable_prod_iff

/- Theorem D: Hopf subalgebras of amenable cocommutative Hopf algebras are
amenable. -/
#check HopfAmenability.isAmenableHopfAlgebra_of_hopfSubalgebra

/- Theorem E: the middle algebra of a cleft exact Hopf sequence is amenable
exactly when its kernel and quotient are amenable. -/
#check HopfAmenability.isAmenableHopfAlgebra_cleftExtension_of_components
#check HopfAmenability.isAmenableHopfAlgebra_cleftExtension_iff

/- Theorem F: quotients of permutation modules with a nonzero amenable orbit
are algebraically amenable; in particular every nonzero module over an
amenable group algebra is algebraically amenable. -/
#check HopfAmenability.hasActionFolnerSubspaces_of_quotient_permutationModule
#check HopfAmenability.hasActionFolnerSubspaces_of_isAmenableGroup

/- Theorem G: every locally subexponential-growth Lie algebra (in particular,
every Abelian Lie algebra) is amenable, and amenable Lie algebras are closed
under subalgebras, quotients, extensions, and directed unions. -/
#check HopfAmenability.isAmenableLieAlgebra_iff_algebraicallyAmenable
#check HopfAmenability.isAmenableLieAlgebra_iff_isAmenableHopfAlgebra
#check HopfAmenability.isAmenableLieAlgebra_of_locallySubexponentialGrowth
#check HopfAmenability.isAmenableLieAlgebra_of_isLieAbelian
#check HopfAmenability.isAmenableLieAlgebra_of_injective
#check HopfAmenability.isAmenableLieAlgebra_quotient
#check HopfAmenability.isAmenableLieAlgebra_extension_iff
#check HopfAmenability.isAmenableLieAlgebra_directedUnion

/- Smith's theorem: for a finitely generated Lie algebra, subexponential
Lie growth is equivalent to locally subexponential growth of its UEA. -/
#check HopfAmenability.isSubexponential_lieGrowth_iff_ueaGrowth
#check HopfAmenability.hasSubexponentialLieGrowth_iff_uea

/- Theorem H: elementary and subexponentially amenable Lie algebras form
distinct classes in every characteristic. -/
#check HopfAmenability.IsElementaryLieObject.isSubexponentiallyAmenable
#check HopfAmenability.IsSubexponentiallyAmenableLieObject.isAmenable
#check HopfAmenability.elementaryLieAlgebras_ne_subexponentiallyAmenableLieAlgebras_general

/- Theorem I: an explicit finitely generated amenable Lie algebra has
exponential growth and a locally finite-dimensional kernel with
one-dimensional quotient. -/
#check HopfAmenability.exists_amenable_exponentialGrowth_locallyFiniteByOne

/- Theorem J: amenability passes unconditionally to the concrete
augmentation-associated graded Hopf-module coalgebra. -/
#check HopfAmenability.isAmenable_associatedGraded
#check HopfAmenability.IsAmenableHopfModuleCoalgebra.associatedGraded

/- Supporting group permanence: group amenability agrees with amenability of
the group Hopf algebra, descends to subgroups, and is preserved and reflected
by normal extensions.  The quotient group algebra is also identified with
the quotient by the explicit augmentation ideal. -/
#check HopfAmenability.isAmenableGroup_iff_groupAlgebra
#check HopfAmenability.isAmenableGroup_subgroup
#check HopfAmenability.isAmenableGroup_normalExtension_iff
#check HopfAmenability.groupAlgebra_projection_ker
#check HopfAmenability.groupAlgebraQuotientEquiv
