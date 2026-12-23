# Codex handoff: extensive amenability of Hopf-algebra modules

## Task and completion contract

Formalize the main results of Laurent Bartholdi's *On amenability of algebras, II: extensive amenability* in the existing [hopfamenability repository](https://github.com/laurentbartholdi/hopfamenability). Extend that project; do not create a separate Lean project or rebuild its rounding machinery independently.

Implement the symmetric-algebra results, the exterior-algebra analogues, and the stated comparison results listed below. Reuse the existing proved lemmas. Export and document the new endpoints in `Amenability.lean`, with comments explaining the mathematical statements and a `#check` for every endpoint. Add statement-conformance tests and axiom audits.

The implementation is complete only when the required coverage table is filled by proved declarations with exactly the stated hypotheses and the checks in the final section pass. Definitions, conditional wrappers, or proofs for only finite-dimensional modules are not substitutes. Work in dependency order through all phases; do not present an intermediate phase as the finished task.

This is an implementation handoff, not a report that the new results have already been formalized.

## Inputs and inspected baseline

Read these before implementing:

1. `AGENTS.md`, `docs/ARCHITECTURE.md`, `docs/MAIN_THEOREMS.md`, and the complete `docs/LEAN_ROUNDING_PROOF.md`.
2. The current manuscript: `/Users/laurent/tex/math/amenalgebra/aa2.tex`.
3. The preceding rounding manuscript: `/Users/laurent/tex/math/amenalgebra/aa3.tex`, also published as [Amenability of Lie, Group and Hopf algebras, arXiv:2609.10373](https://arxiv.org/abs/2609.10373).
4. Juschenko–Matte Bon–Monod–de la Salle, [Extensive amenability and an application to interval exchanges](https://arxiv.org/abs/1503.04977): Definition 1.1, Theorem 1.3, and Lemma 2.2, especially (iv). Consult the exact versions cited by `aa2.tex`.
5. When needed, Section 9 of Bartholdi's [Amenability of groups and G-sets](https://arxiv.org/abs/1705.04091), especially the definitions and lamp-action formulation cited in the manuscript.

Preparation snapshot, 20 September 2026:

- Local checkout: `/Users/laurent/tex/math/amenalgebra/hopfamenability`.
- Verified origin: `https://github.com/laurentbartholdi/hopfamenability.git`.
- Inspected commit: `e2d0d1c37b78196f5473e074625263c77107de37`.
- Lean and mathlib are pinned to `v4.34.0-rc2`.
- Manuscript SHA-256: `1e306b7b35980ec73ea515c5eb7c86092d4b62ad47d2f00b44b230555edf5c6b`.
- The checkout was clean before adding this handoff. Preparation inspected source; it did not run a baseline Lean build or establish that local HEAD equals remote HEAD.

Recheck the current checkout, toolchain, manuscript, and declarations before editing. Do not reset user changes or change toolchain versions. Historical handoffs contain superseded API descriptions: reconcile those with the current source and architecture. Do not resurrect the discarded proof chains in `Amenability/Dead`.

The absolute manuscript paths are inputs on the author's machine, not portable repository dependencies. If working elsewhere, obtain the manuscripts before claiming conformance. Use TeX labels rather than assuming theorem numbers remain unchanged.

## Mathematical scope and conventions

Work over an arbitrary field \(k\), with a cocommutative Hopf algebra \(A\), and arbitrary left \(A\)-modules compatible with their \(k\)-vector-space structures. Do not add finite-dimensionality, countability, characteristic-zero, algebraic-closure, or \(A\)-linear splitting hypotheses to public theorems.

For the symmetric construction, put \(R=\operatorname{Sym}_k(M)\) and
\[
 B=R\#A,\qquad
 (r\#a)(s\#b)=\sum r(a_{(1)}s)\#a_{(2)}b,\qquad
 (r\#a)s=r(as).
\]
The generators of \(R\) are primitive. The smash product is an actual algebra and, here, a cocommutative Hopf algebra. Extensive amenability means algebraic amenability of this actual \(B\)-module \(R\).

For the exterior construction use \(R=\bigwedge_k M\), \(A\) purely even, and \(M\) purely odd. Use the Hopf **superalgebra** convention with Koszul signs. The underlying associative smash algebra acts on \(R\), so its module amenability is the ordinary algebraic predicate. Do not introduce an auxiliary parity element \(t\), and do not install a false ordinary bialgebra/Hopf instance for the primitive exterior coproduct outside characteristic two.

The zero module is extensively amenable for both constructions. It is not ordinarily amenable. The nonzero assumption belongs in the implication from extensive to ordinary amenability, not in the extensive-amenability definition.

The general equivalence of symmetric and exterior extensive amenability is explicitly open in the manuscript. Do not prove a weakened statement and label it that equivalence, or assume the equivalence. All duality questions are out of scope.

## Required theorem coverage

The article's Definition A, Proposition B, and Theorems C–F are **not** the repository's earlier Theorems A–J. Preserve all old files and public endpoints. Give the new results descriptive names in a clearly identified namespace or module family.

Names in the final column are suggestions, not existing declarations. Adjust them to repository conventions, retaining a precise source-to-Lean mapping.

| Source in `aa2.tex` | Required statement | Suggested new endpoint |
|---|---|---|
| Definition A | Extensive amenability via the concrete symmetric smash action | `IsExtensivelyAmenableModule` |
| Proposition B, `prop:locally-finite` | Every locally finite \(A\)-module is extensively amenable | `isExtensivelyAmenable_of_locallyFinite` |
| Theorem C, `thm:ext=>amen` | A nonzero extensively amenable module is ordinarily amenable | `IsExtensivelyAmenableModule.isAmenable` |
| Theorem D, `thm:amen=>reg` | If \(A\) is amenable, every \(A\)-module is extensively amenable; include the regular-module corollary | `isExtensivelyAmenable_of_amenableHopfAlgebra` |
| Theorem E, `thm:exact` | In every short exact sequence \(0\to M\to N\to P\to0\), \(N\) is extensively amenable iff \(M\) and \(P\) are | `isExtensivelyAmenable_exact_iff` |
| Theorem F, `thm:group` | Over every field, \(k[X]\) is extensively amenable iff the \(G\)-set \(X\) is extensively amenable | `isExtensivelyAmenable_permutationModule_iff` |
| Corollary 1.2, `cor:all-modules` | \({}_AA\) is amenable iff all nonzero ordinary left \(A\)-modules are amenable | `isAmenableHopfAlgebra_iff_all_nonzero_modules` |
| Corollary 3.2, `cor:unions` | Submodules, quotients, extensions, arbitrary direct sums, and locality on directed unions | Separate named permanence endpoints |
| Theorem 5.2, `thm:exterior` | Exterior analogues of Proposition B, Theorems C–E, and Corollary 3.2 | Matching `IsExteriorExtensivelyAmenableModule` endpoints |
| Theorem 5.3, `thm:comparison-perm` | Exterior extensive amenability of \(k[X]\) iff extensive amenability of \(X\), hence symmetric iff exterior for permutation modules | `isExteriorExtensivelyAmenable_permutationModule_iff` |
| Proposition 5.4, `prop:char-two` | In characteristic two, symmetric implies exterior; the converse holds when \(A\) is generated as an algebra by primitives | Two implications and a conditional equivalence |

Also expose zero-module and finite-dimensional-module corollaries for both versions. “Locally finite” means that every finite-dimensional \(k\)-subspace lies in a finite-dimensional \(A\)-submodule, not that the whole module is finite-dimensional.

The supporting infrastructure includes Lemmas 1.1 (`lem:tensor`), 1.3 (`lem:induction`), 4.1 (`lem:families`), 4.2 (`lem:pivots`), 5.1 (`lem:pointed`), and the filtered-space observation before Theorem 3.1. Prove these where used, or give a fully proved alternative route to the same public statements. Do not assume them as proof packages.

After the named results, generalize the characteristic-two argument to the characteristic-\(p\) truncated symmetric construction in the final remark, if practical. Track this remark and the ancillary lamp-action comparisons separately from the required named results; do not claim they are formalized unless they have actual checked endpoints.

## Existing APIs to reuse

All paths below are relative to the repository. Most project declarations are in namespace `HopfAmenability`; check their actual namespaces and parameters before applying them.

### Ordinary amenability and actions

- `Amenability/HopfModuleCoalgebraAmenability.lean`:
  `HasActionFolnerSubspaces`, `IsAmenableHopfModuleCoalgebra`.
- `Amenability/HopfActionSubspace.lean`:
  `actionSubspace`, `actionExpansion`, `actionSubspace_eq_map₂`,
  `actionExpansion_eq_actionSubspace_of_one_mem`, and finite-dimensionality lemmas.
- `Amenability/HopfAlgebraAmenability.lean`:
  `IsAmenableHopfAlgebra`, `IsAlgebraicallyAmenableHopfAlgebra`,
  `isAmenableHopfAlgebra_iff_algebraicallyAmenable`.
- `Amenability/ProjectiveAmenability.lean` already defines
  `algebraModuleExpansion` and `IsAlgebraicallyAmenableModule`
  for an arbitrary associative algebra, with no coalgebra on the module.

Prefer the last predicate for a common symmetric/exterior interface. If its current file position causes inappropriate dependencies, extract its definitions and basic facts into a lower-level module, preserving existing names and import compatibility. Prove its equivalence with `HasActionFolnerSubspaces` in the Hopf setting. Do not invent a third unrelated ordinary-amenability predicate.

The existing predicates require \(E\ne0\) and use rational \(\epsilon>0\) with
\[
 \dim(E+FE)\le(1+\epsilon)\dim E.
\]
The manuscript uses a strict boundary inequality, which already forces \(E\ne0\). Prove equivalence by reducing the tolerance, and, if using real tolerances, by rational approximation. **Do not delete the explicit nonzero requirement from the existing non-strict Lean predicate.**

Prove reusable invariance under equivariant linear equivalences and change of acting algebra through a surjection. Do not use ordinary submodule/quotient permanence indiscriminately: arbitrary ordinary amenable modules do not have those permanence properties.

### Rounding and tensor extraction

Use the proved endpoints:

- `Amenability/TheoremA.lean`:
  `exists_finiteSubcoalgebra_expansion_ratio_le`,
  `isAmenableHopfModuleCoalgebra_iff_hasActionFolnerSubspaces`.
- `Amenability/TheoremB.lean`:
  `IsAmenableHopfModuleCoalgebra.of_surjective_coalgHom`.
- `Amenability/TheoremC.lean`:
  `isAmenableHopfAlgebra_iff_all_nonzero_moduleCoalgebras`.

The last theorem concerns **module coalgebras**, not all ordinary modules. Corollary 1.2 is a new strengthening; prove it rather than relabelling the old theorem.

Much of `TheoremB.lean` already treats ordinary tensor factors before its `section Coalgebra`. Inspect and reuse:

- `diagonalHopfAction`, `diagonalHopfActionBy`;
- `IsHopfModuleMap.map_actionSubspace`, `IsHopfModuleMap.map_actionExpansion`;
- `tensorSubspace_sup`, `tensorSubspace_inf`, `tensorSubspaceAdmissibleFamily`;
- `coefficientRank`, `coefficientDensitySubspace_semistable`,
  `coefficientDensitySubspace_largest`, `exists_finite_tensor_envelope`;
- `coefficientDensity_codimOne`, `coefficientDensity_transfer_of_completeFlag`,
  `coefficientDensity_secondFactor_transfer`;
- `exists_coefficient_ratio_le_of_pointwise_transfer`;
- `exists_action_ratio_le_of_finite_extension`.

The final `exists_action_ratio_le` in that file is coalgebra-quotient-specific. Generalize the earlier coefficient machinery for the new tensor-factor lemma; do not pretend the final declaration already states it. If extracting generic code, retain compatibility imports rather than copying the whole proof.

Relevant lower-level files include `DensityLattice`, `DensityExistence`, `DensityFiltration`, `DensityRounding`, `RoundingCore`, `TensorSemistability`, `CompleteSubcoalgebraFlag`, `CocommutativeSplittingFlag`, `CodimOneCoalgebraStep`, `CoalgebraBaseChange`, and `HopfModuleCoalgebraBaseChange`.

### Normal bases and extensions

- `Amenability/HopfExactSequence.lean`: `CleftExactSequence` is intrinsic structural data.
- `Amenability/CleftNormalBasis.lean`:
  `CleftExactSequence.rightNormalBasisLinearEquiv`,
  `.rightNormalBasis`, `.rightNormalBasis_tmul`,
  `.leftCoaction_rightNormalBasis_tmul`.
- `Amenability/CleftAmenability.lean`:
  `.rightNormalBasis_symm_mem_of_leftCoaction_mem`,
  `.leftCoaction_mul_section_mem`,
  `.exists_finite_extension_defect`,
  `.rightNormalBasis_symm_mul_inclusion_mem`.
- `Amenability/TheoremE.lean`:
  `isAmenableHopfAlgebra_cleftExtension_of_components`,
  `isAmenableHopfAlgebra_cleftExtension_iff`,
  `cleftExactSequence_amenable_iff`.

For the new induction lemma, \(Q=B/BK^+\) is a module coalgebra and need not be a Hopf algebra; \(K\) need not be normal. Existing cleft-exact-sequence theorems supply proof infrastructure, not a direct replacement for Lemma 1.3. Generalize their finite-coefficient and comodule arguments.

For the split smash extension with an actual Hopf quotient, use `isAmenableHopfAlgebra_cleftExtension_of_components`. Avoid routing through the full equivalence and unnecessarily inheriting projectivity assumptions.

### Filtrations

`Amenability/FilteredInitial.lean` already has generic descending-filtered vector-space constructions:

- `exists_inf_filtration_eq_bot`, `exists_filtration_comap_eq_bot`;
- `inducedFiltration`, `initialSubspace`, `liftHomogeneousSubspace`;
- `finiteDimensional_liftHomogeneousSubspace`,
  `finiteDimensional_initialSubspace`,
  `finrank_initialSubspace`, `initialSubspace_ne_bot`.

However, `actionExpansion_initialSubspace_le` and the final results in `AugmentationLeadingSymbols.lean` and `TheoremJ.lean` are specialized to the existing augmentation setup. Generalize the action compatibility where necessary. The article requires both an increasing weight filtration and a separated decreasing **relative** augmentation filtration.

### Groups, growth, and mathlib

- `Amenability/GroupAmenability.lean`:
  `groupActionRepresentation`, `groupAlgebraModule`, `group_single_smul_single`,
  `groupActingSubcoalgebra`, `pointSpan`, `groupSetExpansion`,
  `IsAmenableGroupAction`, `HasGroupFolnerSubspaces`,
  `isAmenableGroupAction_iff_hasFolnerSubspaces`,
  `isAmenableGroupAction_iff_isAmenableHopfModuleCoalgebra`,
  `exists_groupActingSubcoalgebra_containing`.
  Permutation modules use `X →₀ k`; group algebras use `MonoidAlgebra k G`.
- `Amenability/PermutationModuleAmenability.lean`:
  `finiteGroupSpan`, `configurationTensor`, `finrank_configurationTensor`,
  `exists_submodule_ratio_le_of_finite_configuration`,
  `hasActionFolnerSubspaces_of_amenable_permutation_image`.
- `Amenability/SubexponentialGrowth.lean`:
  `exists_succ_le_mul_of_exponential_bound`,
  `exists_succ_ratio_le_of_subexponential`.
- `Amenability/AlgebraGrowth.lean`: associative growth balls and finite-dimensional growth.
  Inspect before adding growth estimates; do not assume there is already a public theorem covering every commutative algebra.
- Mathlib has `LinearAlgebra.SymmetricAlgebra.Basic` and `.Basis`, including
  `SymmetricAlgebra.equivMvPolynomial` and `Module.Basis.symmetricAlgebra`.
- Mathlib's `RingTheory.Bialgebra.SymmetricAlgebra` supplies the primitive bialgebra, `comul_ι`, `counit_ι`, and cocommutativity. The inspected file does not supply an antipode: search elsewhere, then add it only if missing.
- Mathlib has exterior-algebra basic, basis, and grading files. The repository's `ExteriorShiftDerivation.lean` supplies useful derivation constructions, but is not a Hopf-superalgebra library or a ready proof of the new universal-derivation argument.

Survey the pinned mathlib before implementing smash products, noncommutative balanced tensor products, invariant means, or super structures. Reuse suitable implementations; otherwise build only the genuine structural API needed here.

## Architecture and implementation phases

Proposed new files are organizational suggestions, not pre-existing APIs. A family such as `Amenability/Extensive/…` plus a public `Amenability/ExtensiveAmenability.lean` aggregator is appropriate. Avoid colliding with the earlier manuscript's `TheoremA.lean`–`TheoremJ.lean`.

Maintain the order: structural algebra/linear algebra; generic amenability tools; concrete symmetric/exterior actions; extensive-amenability definitions and proofs; group comparisons; exports and tests. Structural data may contain actions, maps, inverses, compatibility identities, and exactness. It must not contain the desired amenability conclusion as a field.

### Phase 0 — baseline

Read the inputs, inspect `git status`, and run the existing build and audits. Record pre-existing failures rather than hiding them. Make a live checklist from the coverage table and record proof dependencies, not just filenames.

Keep old exports, CI, and Palomar statements intact. This task does not authorize publishing, pushing, changing registration, or replacing old proofs for style.

### Phase 1 — definitions and the symmetric smash construction

1. Reuse or lower the generic ordinary-module amenability predicate and prove the bridges above.
2. Prove the induced \(A\)-action on `SymmetricAlgebra k M`, its algebra/coalgebra compatibility, and the Hopf structure with primitive generators.
3. Construct \(R\#A\), its multiplication, coalgebra, antipode, embeddings, projection to \(A\), and concrete action on \(R\).
4. Prove functoriality for equivariant module maps, transport along equivalences, and the quotient/factor-through actions.
5. Define symmetric extensive amenability. Prove the zero case and the locally finite proposition.

For local finiteness, place the finitely many polynomial coefficients of a test in \(\operatorname{Sym}V\) for finite-dimensional invariant \(V\). Degree-at-most-\(n\) spaces have dimension \(\binom{n+\dim V}{\dim V}\); a bounded-degree test sends them into degree at most \(n+d\). Prove an arbitrarily small expansion ratio, including \(\dim V=0\). A simpler verified growth argument is acceptable.

### Phase 2 — tensor extraction and ordinary amenability

Prove Lemma 1.1 for ordinary modules \(U,V\): for a finite subcoalgebra \(F\le A\) containing \(1\), and nonzero finite \(E\le U\otimes V\), obtain nonzero finite \(V_0\le V\) with
\[
 \frac{\dim FV_0}{\dim V_0}\le\frac{\dim FE}{\dim E}.
\]
Do not add a coalgebra structure on either tensor factor.

Reuse coefficient-density maximizers, complete-flag transfer, finite splitting extensions, and finite-extension ratio descent. Prove that an amenable submodule of the diagonal tensor product suffices. This is not ordinary amenability passing to an arbitrary quotient.

Prove Corollary 1.2 using the intertwiner
\[
 T(a\otimes m)=\sum a_{(1)}\otimes a_{(2)}m,\qquad
 T^{-1}(a\otimes m)=\sum a_{(1)}\otimes S(a_{(2)})m.
\]
For \(m\ne0\), the first-factor action contains a copy of the regular module; transport it to the diagonal action and extract the second factor. The endpoint must quantify over all nonzero ordinary modules, without `Coalgebra` or `IsHopfModuleCoalgebra` assumptions on them.

For Theorem C construct the equivariant universal derivation
\[
 d:\operatorname{Sym}M\to\operatorname{Sym}M\otimes M,\qquad
 d(mu)=m\,d(u)+u\otimes m.
\]
Given \(m\ne0\), take \(E\) almost invariant for \(F\) and the operators in \(Fm\), put \(E'=E+mE\), and \(V=d(E')\). For \(r=\dim(E\cap\ker d)\),
\[
 \dim V\ge\max(\dim E-r,r)\ge\tfrac12\dim E.
\]
Dimension gain under \(F\) does not increase on taking an equivariant linear image. This makes the tensor product amenable, and the tensor lemma proves the result. Do not assume \(d\) injective or divide by polynomial degrees; that fails in positive characteristic.

### Phase 3 — normal-basis induction and filtered transfer

For Lemma 1.3, build structural data for \(K\le B\), \(Q=B/BK^+\), the left coaction on \(B\), and a section \(\sigma\). Require the actual linear equivalence
\[
 \Theta:Q\otimes K\longrightarrow B,\qquad c\otimes k\mapsto\sigma(c)k
\]
to be right \(K\)-linear and left \(Q\)-colinear. Prove amenability transfer as a theorem, not a field.

Round a \(Q\)-Følner space to a finite subcoalgebra \(C\), put \(D=FC\), and use colinearity and the counit to prove
\[
 F\sigma(C)\subseteq\sigma(D)T
\]
for some finite \(T\le K\) containing \(1\). With a \(T\)-Følner space \(E\le V\), identify \(B\otimes_K V\) with \(Q\otimes V\) and bound expansion of \(C\otimes E\) by \(D\otimes TE\). Choose the tolerance explicitly so \((1+\delta)^2\le1+\epsilon\).

Here \(\otimes_K\) is a balanced tensor product over a potentially noncommutative algebra. Do not use an API requiring `CommRing K`; use a suitable relative tensor product or construct and prove the necessary quotient/universal property.

Separately prove filtered amenability transfer for:

- increasing exhaustive compatible algebra/module filtrations with degree \(-1\) zero;
- decreasing compatible filtrations, with degree zero the whole module and trivial intersection.

Prove dimension preservation for finite subspaces, homogeneous lifts, and
\[
 \operatorname{gr}E+\overline F\,\operatorname{gr}E
 \subseteq\operatorname{gr}(E+FE).
\]
Derive homogeneous-witness reduction for already nonnegatively graded objects. Preserve the old augmentation specialization as a compatible client.

### Phase 4 — symmetric permanence

For Theorem D, prove amenability of the commutative algebra \(\operatorname{Sym}M\), instantiate the split cleft smash extension, and use the existing forward extension theorem followed by module-coalgebra amenability. The newly proved all-ordinary-modules corollary may also be used.

For Theorem E:

- State an intrinsic short-exact-sequence theorem for equivariant linear maps: injectivity, surjectivity, and image equal to kernel. One may first prove the submodule/quotient version and derive this formulation.
- Descent: give \(M\) weight zero and \(N/M\) weight one. Construct the filtrations and equivariant graded identifications with \(\operatorname{Sym}(M\oplus P)\) and its smash product. Apply filtered transfer and the existing coalgebra quotient theorem to both projections, checking the acting-algebra factorizations.
- Ascent: set \(B=\operatorname{Sym}N\#A\), \(K=\operatorname{Sym}M\#A\), \(Q=\operatorname{Sym}P\). Prove \(Q=B/BK^+\), the section from a vector-space splitting, the polynomial right-\(K\) normal basis, colinearity, and
  \(B\otimes_K\operatorname{Sym}M\simeq\operatorname{Sym}N\) as \(B\)-modules. Apply Phase 3.

A vector-space splitting is permitted; an \(A\)-module splitting is not an assumption. Distinguish the tensor product over \(k\) in the normal basis from induction over \(K\).

Derive submodule, quotient, extension, finite and arbitrary direct-sum, and directed-union endpoints. State locality as an iff for a directed family with supremum the whole module; do not require finite-dimensional family members.

### Phase 5 — extensive \(G\)-sets and the symmetric comparison

Formalize the classical notion: a \(G\)-invariant mean on `Finset X` giving full mass to the sets containing each prescribed finite subset. A finite-family predicate is a useful interface, but prove its equivalence with the classical notion rather than defining the group side by the desired module equivalence.

The finite-family criterion says that for every finite \(S\subseteq G\), finite \(T\subseteq X\), and \(\delta>0\), there is a nonempty finite family \(\mathcal K\) of finite subsets, all containing \(T\), with
\[
 \sum_{g\in S}|g\mathcal K\mathbin{\triangle}\mathcal K|<\delta|\mathcal K|.
\]
Reuse existing amenable-action/Reiter/Følner machinery where applicable. For invariant means use bounded real functions and positive normalized functionals, not countably additive probability measures on a discrete infinite set. Arbitrary \(G,X\) require a directed-net/compactness or finite-constraint argument, not an unjustified enumeration.

Prove the averaged pivot-measure lemma for finite subspaces of `Y →₀ k`:

- finite support, nonnegative real weights, total mass \(\dim E\);
- monotonicity under \(E\le E'\);
- equivariance under injective monomial maps, including nonzero scalar multipliers;
- the \(\ell^1\) bound \(2(\dim(E+uE)-\dim E)\);
- the coordinate-intersection lower bound.

Average over orders on a finite coordinate support and prove independence of enlarging that support. An arbitrary choice of pivot basis does not give the required equivariance.

For the forward implication use the monomial basis indexed by `X →₀ ℕ`. Group elements permute coordinates; multiplication by a variable is an injective shift. Normalize pivot measures, prove approximate invariance, and push support to `Finset X`. Prove mass-one containment for every finite set, not merely positive mass at individual coordinates.

For the reverse implication, formalize the needed \(\mathbb Z\)-lamp consequence of the lamp-functor theorem, or prove it directly from the finite-family criterion using finite lamp boxes. A literature citation is not a Lean proof and may not be replaced by an axiom.

Use the affine action \(\mathbb Z^{(X)}\rtimes G\curvearrowright\mathbb Z^{(X)}\), put \(R=k[\mathbb Z^{(X)}]\), and prove amenability of \(R\) over \(R\#k[G]\). For \(I=\ker\varepsilon_R\), use
\[
 I^n\quad\text{on }R,\qquad I^n\#k[G]\quad\text{on the smash algebra}.
\]
This is not the full augmentation filtration of the smash product. Prove separation and the equivariant identifications
\[
 \operatorname{gr}_I R\simeq\operatorname{Sym}(k[X]),\qquad
 \operatorname{gr}(R\#k[G])\simeq\operatorname{Sym}(k[X])\#k[G].
\]
Reduce finite-support calculations to Laurent polynomials in finitely many variables, using the retraction sending other generators to \(1\). Check characteristic independence, then apply generic filtered transfer.

A different fully checked proof is welcome if it avoids unnecessary infrastructure without weakening the theorem. Record its relationship to the manuscript.

### Phase 6 — supercoalgebra transfer and exterior results

Build the graded/super structures with
\[
 (u\otimes v)(u'\otimes v')=(-1)^{|v||u'|}uu'\otimes vv',
 \qquad \tau(u\otimes v)=(-1)^{|u||v|}v\otimes u.
\]
Use nonnegative degree and parity modulo two. Prove the exterior smash action and primitive exterior supercoproduct over every field.

For Lemma 5.1, do not simply remove cocommutativity hypotheses from ordinary results. Formalize the required graded transfer:

1. Finite spaces embed in finite homogeneous subcoalgebras.
2. For a nonnegatively graded Hopf superalgebra with cocommutative degree-zero part, finite homogeneous testing coalgebras acquire complete homogeneous flags after a finite splitting-field extension.
3. In a homogeneous codimension-one step, prove both triangular coproduct relations with even group-like elements \(g,h\).
4. For \(\Pi(c)=(-1)^{|c|}c\), the kernel calculations use \(\phi\otimes g\) and \(h\Pi^{|a|}\otimes\phi\). Check invertibility and the tensor-kernel intersections with signs present.
5. Reuse density, dimension, and semistability arguments on graded subspaces/subcoalgebras. Descend **transfer inequalities** from a purely even finite field extension, then round over the original field. Do not restrict scalars on a rounded coalgebra and falsely regard it as a subcoalgebra of the original space.
6. Derive graded tensor extraction, even counital quotient permanence, and normal-basis induction. State homogeneous quantitative hypotheses; obtain arbitrary finite tests through homogeneous-hull and homogeneous-witness reductions.

For exterior permanence use exterior normal forms. Keep the weight filtration for exactness distinct from total exterior degree used in super transfer. For local finiteness, \(\bigwedge V\) itself is finite-dimensional and invariant for a suitable finite invariant \(V\).

For amenable \(A\), use the exterior normal-basis induction and quotient argument. Do not invoke an ordinary Hopf extension theorem on a super Hopf algebra.

For implication to ordinary amenability, use \(J=\bigwedge^{>0}M\), the projection killing constants, and a test including multiplication by nonzero \(m\). Handle the small-dimension case by integrality as in the manuscript. Prove the equivariant injection
\[
 J\longrightarrow(\bigwedge M)\otimes M
\]
from coproduct components of bidegree \((n-1,1)\), using disjoint nonempty basis supports. Do not divide by \(n\). Apply ordinary tensor extraction for the original, purely even \(A\).

### Phase 7 — exterior permutation modules and comparisons

For \(k[X]\), the exterior basis is indexed by `Finset X` and the group acts by signed permutations. Cover both signs and characteristic two.

- From a finite-family witness, choose the compulsory subset so that each positive-degree coefficient in the smash test annihilates the appropriate wedge monomials after the group action. The other terms are signed permutations.
- Conversely, use pivot measures and multiplication \(c_x\). For \(e=\dim E\), \(V_1\) the span of subsets containing \(x\), and \(r=\dim(E\cap V_1)\), prove
  \(\dim(E+c_xE)-e\ge e-2r\).
  The resulting invariant mean has every coordinate marginal at least \(1/2\). Prove the positive-marginal amplification criterion needed from JMMdS Lemma 2.2(iv); positive marginal is not full mass without this step.

Derive symmetric/exterior equivalence for permutation modules from their group-action comparisons.

In characteristic two, prove the ideal generated by squares in \(\operatorname{Sym}M\) is \(A\)-stable using cocommutativity. Identify the quotient with \(\bigwedge M\), then apply module-coalgebra quotient permanence with the smash-action factorization.

For the converse under primitive generation, let \(R^{[2]}\) be the subalgebra generated by squares. Prove primitives annihilate it, hence \(A\) acts through its counit. Use
\[
 B=\operatorname{Sym}M\#A,\quad K=R^{[2]}\#A,\quad Q=\bigwedge M
\]
and the squarefree section/even-exponent normal form in Lemma 1.3. Prove colinearity and the induced-module identification; do not assume these in the public theorem. Primitive generation is an algebra-generation condition, not a finite-generation or perfect-field assumption.

For the optional characteristic-\(p\) remark, use \(p\)-th powers, reduced exponents \(0,\ldots,p-1\), and a prime characteristic hypothesis.

The characteristic-two map \(x\mapsto u_x-1\) to the binary-lamp group algebra is an equivariant **algebra** isomorphism, not a primitive-Hopf isomorphism: the group-like coproduct has an extra \((u_x-1)\otimes(u_x-1)\) term.

## Proof integrity and integration

Follow the exact new-file copyright header in `AGENTS.md`, qualified imports, and existing elaboration conventions. Do not globally suppress linter or unused-variable warnings. New instances must describe actual constructions, not local axioms or opaque substitutes.

No new `axiom`, `sorry`, `admit`, `sorryAx`, unchecked external oracle, or conclusion-bearing class/structure is allowed. In particular, do not introduce fields such as `amenable_iff`, `tensor_extracts`, or `normalBasis_preserves_amenability` that assume a theorem this task must prove.

The old repository permits `takeuchiWigner_projective_left`, the designated positive-characteristic PSZ placeholder, and independent `Challenge.lean` statement placeholders. Preserve those boundaries; they do not authorize holes here. The intended new proofs should need no project-local axioms. Audit every new endpoint and eliminate accidental dependencies on projectivity or PSZ by using lower-level or one-directional results. Ordinary Lean axioms such as `propext`, `Classical.choice`, and `Quot.sound` are not project-local mathematical assumptions.

Keep `Solution.lean` independent of `Challenge.lean`. Do not alter old Palomar challenge statements or comparator metadata merely to accommodate the new development.

Required integration:

- Add a public extensive-amenability import to `Amenability.lean`.
- Retain every old check and add a distinct “Extensive amenability article” section with a mathematical comment followed by `#check` for each new main result and permanence endpoint.
- Extend `Amenability/AxiomAudit.lean` with `#print axioms` for the new endpoints.
- Add `Amenability/Tests/ExtensiveAmenability.lean` with explicit theorem types, not just name-existence checks.
- Update `docs/MAIN_THEOREMS.md` with a separately headed mapping for this article, including hypotheses and TeX labels; preserve the old A–J table.
- Update `docs/ARCHITECTURE.md` and `docs/LEAN_ROUNDING_PROOF.md` if shared interfaces move or change materially.
- Extend architecture checks/CI only where necessary for new modules/tests. Keep shell checks portable: current CI scripts use `grep`, not an assumed installation of `rg`.

Conformance tests should detect accidental assumptions. Include zero modules, finite-dimensional modules, general locally finite modules, arbitrary permutation actions, and specialization over \(\mathbb Q\), \(\mathbb F_2\), and an odd positive-characteristic field. Test the exact-sequence endpoint with intrinsic exactness data and no equivariant section argument. Check that ordinary-module theorems require no coalgebra instances and arbitrary direct sums/unions have no finite-index restriction.

A `#check` alone does not ensure the intended hypotheses. Use explicit `example` statements and inspect inferred types and axiom dependencies.

## Verification and final deliverables

Build changed prerequisites before checking dependent files. Compile **each new or modified proof/test file** with warnings treated as errors. Checking only a top-level import does not recheck warnings in cached dependencies.

From the repository root, final verification includes:

~~~sh
lake build
lake env lean -DwarningAsError=true Amenability.lean
lake env lean -DwarningAsError=true Amenability/AxiomAudit.lean
lake env lean -DwarningAsError=true Amenability/Tests/ManuscriptConformance.lean
lake env lean -DwarningAsError=true Amenability/Tests/ExtensiveAmenability.lean
bash scripts/check_architecture.sh
bash scripts/check_palomar.sh
git diff --check
~~~

Also run the warning-as-error command on each changed/new `.lean` file individually, and inspect a source search for forbidden declarations in new code. Audit the actual `#print axioms` output: a textual search alone does not establish proof closure.

Do not blanket-apply the no-placeholder rule to pre-existing `Challenge.lean` declarations or silently remove the old designated PSZ input. Run their established regression checks instead. If a pre-existing warning/failure blocks a check, record it precisely and resolve it only within the authorized scope. Do not report a failed or unrun check as passing.

Deliver:

1. The implemented modules and preserved old API.
2. Updated top-level checks, conformance tests, axiom audit, and source-to-Lean theorem map.
3. A concise report listing every required result, its declaration, and checked axiom dependencies.
4. Exact verification commands and outcomes, identifying any optional remark not formalized.

Do not stop at “the infrastructure is ready” or silently omit exterior or group-action results. Conversely, if formalization exposes a genuine mathematical gap, state the precise obstruction and any needed revised hypothesis; do not conceal it in an axiom or strengthen hypotheses without disclosure.
