# Reading guide: Theorems 3.23 and 3.29 of arXiv:2606.22637 in Lean

This repository is a Lean 4 formalization, on top of Mathlib, of two theorems of H. Guo, *Ogus's conjecture on
F-isocrystals*, [arXiv:2606.22637v1](https://arxiv.org/abs/2606.22637v1):

- **Theorem 3.23** (primitive purity at the finite level), in its linear version and in its Frobenius version with
  heights;
- **Theorem 3.29** (primitive purity at the infinite level), under one hypothesis that is not in the paper: the
  Frobenius $`\varphi_A`$ of the prism is finite (§1c). The Breuil–Kisin prism satisfies it.

This guide is written for readers who know prisms, Frobenius modules and the paper, and have not used Lean. It puts
each Lean statement next to the paper's text and reads it in words, so that the statements can be checked against
the paper without reading any proof.

**What has to be read, and what Lean checks.**

- *The statements.* They are in 12 files, 1,860 lines in all (table below): the three theorem files and the
  9 files of definitions they use. A formal theorem says what its statement says, and the statement means what
  its definitions mean, so these files are all one has to read. This guide shows every definition in them that
  the statements depend on; what it leaves out are lemmas, which serve only as side conditions inside definitions
  or as steps of proofs.
- *The proofs.* In each theorem file, everything after `:=` is a proof: one line `exact …` that applies a theorem
  proved in `PrimitivePurity/Proofs/`. Lean accepts the file only if this proves exactly the statement above it.
  The `by …` blocks and lemma proofs inside the definition files are proofs too.
- `lake build` checks all proofs of the library.
- `lake env lean scripts/Axioms.lean` prints the axioms the three theorems depend on: only `propext`,
  `Classical.choice` and `Quot.sound`, the standard axioms on which Mathlib rests. So no step is left unproved
  (`sorry`) and no further axiom is assumed.
- `lake comparator`, run on `Challenge/` (the three theorem files as the author approved them: they import only the
  definition files, and their proofs are `sorry`), re-checks that the library proves exactly these statements, with
  only these axioms; with `--paranoid` it replays all proofs through Lean's kernel and five further kernels.

*Why the proof files need not be read.* The theorem files import the proof files, and one of those changes how the
statement of Theorem 3.29 elaborates: the last line of `PrimitivePurity/Proofs/InfiniteLevel.lean` raises the
priority of an instance (`CategoryStruct.toQuiver`; the comment there explains why). The comparator is what makes this
harmless: it checks that each statement, elaborated with only the definition files imported (`Challenge/`), is
exactly the one proved, including every definition it uses. The statements also use definitions from Mathlib; Part 0
explains the ones that occur.

The commands are explained in the [README](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/README.md).

| File (to read) | Lines | Contents | Guide |
|---|---|---|---|
| [`PrimitivePurity/Statements/Thm323.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Statements/Thm323.lean) | 48 | Theorem 3.23, linear version | §1a |
| [`PrimitivePurity/Statements/Thm323Frobenius.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Statements/Thm323Frobenius.lean) | 52 | Theorem 3.23, Frobenius version with heights | §1b |
| [`PrimitivePurity/Infinite/Statements/Thm329.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Statements/Thm329.lean) | 46 | Theorem 3.29 | §1c |
| [`PrimitivePurity/Defs/Prism.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean) | 285 | the prism, $`A_{L_\mathfrak{p}}`$, the Frobenius maps mod $`p^n`$ | §2A |
| [`PrimitivePurity/Defs/CompletedFrobenius.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/CompletedFrobenius.lean) | 187 | the Frobenius of $`A_{L_\mathfrak{p}}`$ is the right one | §2B |
| [`PrimitivePurity/Defs/FrobeniusModule.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean) | 192 | Frobenius modules, heights, base change | §2C |
| [`PrimitivePurity/Defs/Reflexive.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Reflexive.lean) | 71 | reflexive modules | §2D |
| [`PrimitivePurity/Defs/Tuples.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean) | 316 | the tuple categories $`\mathcal{G}_{(A,I),n}`$, $`\mathcal{G}^\varphi_{(A,I),n}`$ | §2E |
| [`PrimitivePurity/Defs/BaseChangeFrob.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/BaseChangeFrob.lean) | 262 | the tensor product functor on Frobenius modules | §2E |
| [`PrimitivePurity/Infinite/Defs/Completion.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean) | 242 | $`A\langle 1/I\rangle`$, $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$ and their Frobenius | §2F |
| [`PrimitivePurity/Infinite/Defs/Tuples.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean) | 126 | the tuple category $`\mathcal{G}^\varphi_{(A,I)}`$ ($`n = \infty`$) | §2G |
| [`PrimitivePurity/Infinite/Defs/Saturated.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Saturated.lean) | 33 | saturated Frobenius modules | §2H |

**Line numbers of the paper.** Comments in the Lean files cite the paper as `Ogus.tex` lines …, or by
line number alone. These are line numbers of the file `Ogus.tex` in the TeX source of
arXiv:2606.22637v1 (on arXiv: “TeX source”). This guide quotes the passages it needs, rendered, with the same line
numbers; “line 1910” below means line 1910 of `Ogus.tex`.

**How to use this guide.** Part 0 is a glossary of the Lean notation; Part 1 reads the three theorems clause by
clause; Part 2 is a reference for the definitions; Part 3 lists the conventions where the Lean text reads the paper
in a particular way. Deviations (V1–V10, U1–U5) and proof routes (R1–R3) are explained in [`docs/DEVIATIONS.md`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/docs/DEVIATIONS.md), errata of
the paper (E1–E21) in [`docs/ERRATA.md`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/docs/ERRATA.md).

## Part 0. Reading Lean: a glossary

Lean is a typed language: every object has a type, written `x : X` (“`x` is an element of `X`”; if `X` is a
proposition, “`x` is a proof of `X`”). The tables cover the constructs that occur in the declarations shown in this
guide. Universe annotations (`.{u}`, `Type u`, `Type*`, `universe u`) only control set-theoretic size and can be
ignored.

### Declarations

| Lean | Meaning |
|---|---|
| `theorem T (hyps) : S := proof`, also `lemma` | the theorem `T`: under the hypotheses `hyps`, the statement `S` holds. After `:=` comes the proof |
| `def X (args) : Y := e` · `abbrev X … := e` | `X` is defined to be `e`, an element of `Y` · the same, as an abbreviation that Lean unfolds automatically |
| `structure X where` followed by lines `f : Y` | a new type: an element of `X` consists of fields `f : Y`, …; for `x : X`, `x.f` is its field `f` |
| `obj X := …`, `map f := …` (after `where`) | the values of the fields of a structure being defined; for a functor, its action on objects and on morphisms (`map_id`, `map_comp` are the proofs of the functor laws) |
| `variable (P : …)` | a standing argument of all later declarations in the same section |
| `namespace N` … `end N` | declarations in between are named `N.X` |
| `P.φ` · `P.ModP n` · `X.HasHeight a b` | dot notation: the field `φ` of `P` · `OrientedTransversalRegularPrism.ModP P n` · `InfFrobTupleCat.HasHeight X a b` (a definition in the namespace of the type of `P` or `X`, applied to it) |
| `by …` | a proof by tactics, checked by Lean. Inside a definition it proves a side condition (a proposition, e.g. that an element is a unit); the definition does not depend on how it is proved |
| `sorry` | a missing proof. It occurs only in `Challenge/` |
| `/-- … -/` · `/-! … -/` · `-- …` | comments: docstring of the next declaration · section comment · line comment. Lean ignores them |
| `noncomputable`, `private`, `@[simp]`, `@[ext]`, `@[nolint …]`, `include … in`, `omit … in`, `open …`, `local notation`, `set_option …` | instructions to Lean (code generation, visibility, automation, naming); no mathematical content |

### Logic, maps and binders

| Lean | Meaning |
|---|---|
| `(x : X)` · `{x : X}` · `[CommRing A]` | explicit argument · implicit argument (Lean infers it) · standing structure found automatically (“`A` is a commutative ring”) |
| `Fact p.Prime` | the hypothesis “`p` is prime” |
| `P → Q` (`P`, `Q` propositions) | `P` implies `Q` |
| `X → Y` (`X`, `Y` types) · `(i : ι) → X i` | maps from `X` to `Y` · a family: one `X i` for every `i`, i.e. an element of $`\prod_i X_i`$ |
| `∀ x : X, P x` · `∃ x : X, P x` · `∃! x, P x` | for all · there exists · there exists a unique |
| `P ∧ Q` · `P ↔ Q` · `¬ P` | and · if and only if · not |
| `fun x => e` | the map $`x \mapsto e`$ |
| `let y := e` | “let `y` denote `e`” |
| `⟨a, b, c⟩` | the element whose fields are `a`, `b`, `c`, in order |
| `rfl` | the proof of an equation whose two sides are equal by definition |
| `(p : A)` · `(𝔓 : Ideal A)` · `((u : Rˣ) : R)` | type ascriptions: the image of the natural number `p` in `A` · the ideal underlying an element `𝔓` of a set of ideals · a unit regarded as an element |
| `Function.Injective f` · `Set.range f` · `Set X` · `x ∈ S` | `f` is injective · the image of `f` · subsets of `X` · membership |

Set-builder notation `{m | P m}` (in `intersectionSet`) is $`\lbrace m : P(m) \rbrace`$.

### Algebra

| Lean | Meaning |
|---|---|
| `R →+* S` · `g.comp f` · `algebraMap R S` | ring homomorphisms $`R \to S`$ · $`g \circ f`$ · the structure map $`R \to S`$ of an `R`-algebra `S` |
| `a ∣ b` · `x • m` · `x ^ k` · `Rˣ` · `IsUnit x` | `a` divides `b` · scalar multiplication · power · the group of units · `x` is a unit |
| `R ⧸ I` · `Ideal.Quotient.mk I` · `Ideal.quotientMap J f h` | $`R/I`$ · the quotient map $`R \to R/I`$ · the map $`R/I \to S/J`$ induced by $`f`$ (`h` proves $`f(I) \subseteq J`$) |
| `Ideal.span {a, b}` · `I ^ n` · `I.comap f` | the ideal $`(a, b)`$ · $`I^n`$ · the preimage $`f^{-1}(I)`$ |
| `I • N` · `Ideal.Quotient.factorPow I h` | for an ideal $`I`$ and a submodule $`N`$: the submodule $`IN`$ · the projection $`R/I^m \to R/I^n`$ for $`n \le m`$ (`h` proves $`n \le m`$) |
| `associatedPrimes A M` · `I.minimalPrimes` | $`\mathrm{Ass}_A(M)`$ · the primes minimal over $`I`$ |
| `Localization.Away d` · `Localization.AtPrime 𝔓` | $`R[1/d]`$ · $`A_\mathfrak{P}`$ |
| `Localization.awayLift g d h` · `Localization.awayMap f d` · `Localization.localRingHom …` | the map $`R[1/d] \to S`$ extending $`g : R \to S`$ (`h`: $`g(d)`$ is a unit) · the map $`R[1/d] \to S[1/f(d)]`$ induced by $`f`$ · the map $`A_\mathfrak{P} \to A_\mathfrak{P}`$ induced by a map with $`f^{-1}(\mathfrak{P}) = \mathfrak{P}`$ |
| `LocalizedModule S M` · `LocalizedModule.mkLinearMap S M` | $`S^{-1}M`$ · the map $`M \to S^{-1}M`$ |
| `Submonoid.powers d` · `𝔓.primeCompl` | $`\lbrace 1, d, d^2, \dots \rbrace`$ · $`A \smallsetminus \mathfrak{P}`$ |
| `AdicCompletion I R` · `AdicCompletion.evalₐ I n` · `AdicCompletion.liftRingHom I f h` | $`\varprojlim_n R/I^n`$ · its projection to $`R/I^n`$ · the map into it assembled from compatible maps `f n` to the levels |
| `IsAdicComplete I A` | $`A`$ is $`I`$-adically separated and complete |
| `IsSMulRegular M d` | multiplication by $`d`$ on $`M`$ is injective ($`M`$ is $`d`$-torsionfree) |
| `Module.Finite R M` · `Module.Projective R M` · `Module.Free R M` | $`M`$ is finitely generated · projective · free over $`R`$ |
| `RingHom.Finite f`, here `P.φ.Finite` | the target is a finitely generated module over the source via $`f`$ |
| `IsRegularRing A` | $`A`$ is noetherian and all its localizations at primes are regular local rings |
| `Submodule.span R s` · `LinearMap.range f` · `⊤` | the submodule generated by $`s`$ · the image of $`f`$ · the whole module |

### Categories

| Lean | Meaning |
|---|---|
| `ModuleCat R` | the category of $`R`$-modules |
| `X ⟶ Y` · `𝟙 X` · `f ≫ g` | morphisms · identity · the composite “first `f`, then `g`”, i.e. $`g \circ f`$ |
| `C ⥤ D` · `F.obj X` · `F.map f` · `F ⋙ G` | functors · $`F`$ on an object · on a morphism · the composite “first `F`, then `G`”, i.e. $`G \circ F`$ |
| `X ≅ Y` · `e.hom` · `e.inv` · `e.symm` · `e ≪≫ e'` | isomorphisms · the map $`X \to Y`$ of `e` · its inverse · the inverse isomorphism · composite |
| `η : F ⟶ G` (functors `F`, `G`) · `η.app X` | a natural transformation · its component at `X` |
| `η : F ≅ G` (functors `F`, `G`) · `η.hom.app X` | a natural isomorphism · its component $`\eta_X : F(X) \to G(X)`$ |
| `eqToIso h` | the identity, as an isomorphism between two objects that `h` proves equal |
| `IsIso f` · `F.Full` · `F.Faithful` | `f` is an isomorphism · `F` is full · `F` is faithful |
| `ObjectProperty C` · `P.FullSubcategory` · `P.ι` | a property of objects of `C` · the full subcategory of the objects with that property · its inclusion functor into `C` |
| `X.obj` · `X.property` | for an object `X` of `P.FullSubcategory`: the underlying object of `C` · the proof that it has `P` |
| `ModuleCat.extendScalars f` · `ModuleCat.restrictScalars f` | base change $`M \mapsto S \otimes_R M`$ along $`f : R \to S`$ · an $`S`$-module regarded as an $`R`$-module via $`f`$ |
| `(ModuleCat.extendRestrictScalarsAdj f).unit.app M` | the canonical $`R`$-linear map $`M \to S \otimes_R M`$, $`m \mapsto 1 \otimes m`$ (Mathlib puts the ring on the left; where the paper writes $`M \otimes_R S`$, so does this guide, with $`m \otimes 1`$ for the same element) |
| `ModuleCat.extendScalarsComp f g` | the canonical isomorphism $`T \otimes_R M \cong T \otimes_S (S \otimes_R M)`$ (for $`f : R \to S`$, $`g : S \to T`$) |

**`.hom` has three meanings**, all “the map underneath”: for an isomorphism `e`, `e.hom` is its forward morphism;
for a morphism `f` of weak Frobenius modules or of tuples, `f.hom` is the map of modules it consists of; for a
morphism `f : M ⟶ N` in `ModuleCat R`, `f.hom` is the $`R`$-linear map, to which `Function.Injective` and `Set.range`
apply. For instance, in Theorem 3.29, `(X.obj.glue q).hom.hom` is the map of modules underlying the isomorphism
$`\alpha_\mathfrak{p}`$.

### Questions that come up on a first reading

- **What are `η` and `ι` in the statements?** In `∃ η : F ⋙ … ≅ …, …`, the letter `η` is the name of the natural
  isomorphism whose existence is asserted (“there is a natural isomorphism $`\eta`$ such that …”); `η.hom.app X` is its
  component $`\eta_X`$ at `X`, and `(η.hom.app X).et` the étale component of that morphism of tuples. In
  `(IsReflexive (P.dModP n)).ι`, `ι` is Mathlib's inclusion functor of a full subcategory: composing with it regards
  a reflexive module as a plain module, or an object of $`\mathcal{G}`$ as a plain tuple. In Theorem 3.29, `ιq` is again
  just a name, for the asserted natural map $`\iota_\mathfrak{p} : F(X) \otimes_A A_{L_\mathfrak{p}} \to M_\mathfrak{p}`$.
  (In `Defs/Tuples.lean`, `{ι : Type u}` is unrelated: the index type of the family of rings `T`.)
- **What does `→` mean?** Between propositions it is implication: `IsReflexive d M → IsTuple …` reads “if $`M`$ is
  reflexive, then …”. Between types it forms maps: `X → Y`, or `(i : ι) → X i` for families; `R →+* S` are ring
  homomorphisms. Lean treats the two alike (a proof of `P → Q` is a function turning proofs of `P` into proofs of
  `Q`). The other arrows: `⟶` morphisms, `⥤` functors, `≅` isomorphisms, and `=>` in `fun x => e` for $`\mapsto`$.
- **How does Lean know that `X` is a tuple?** From its type. In Theorem 3.23, `X : Tuple (P.dModP n) (P.ALocModP n)`,
  and `Tuple d T` is defined as `(IsTuple d T).FullSubcategory`. An object of a full subcategory is a pair: the
  object `X.obj` of the ambient category (here a `WeakTuple`, with fields `et`, `loc`, `glue`) and a proof
  `X.property` that it has the property (here: $`M_{ét}`$ and all $`M_\mathfrak{p}`$ are finite projective). So
  `X.obj.et` is $`M_{ét}`$, `X.obj.glue 𝔓` is $`\alpha_\mathfrak{p}`$, and every object of `Tuple …` carries its proof
  of finite projectivity. Likewise `F.obj X` is a reflexive module, `(F.obj X).obj` the module itself. Morphisms in
  a full subcategory are the morphisms of the underlying objects.
- **What is `rfl` in a definition?** Some arguments are proofs of equations, e.g. the third argument of
  `WeakFrobMod.baseChange f hf he`, a proof that $`f`$ sends $`d`$ to $`e`$. When this holds by definition (both sides
  unfold to the same expression), the proof is `rfl`, and Lean checks it by unfolding.
- **What are `adicMap` and `unitEtLevel`?** Two auxiliary declarations in `Infinite/Defs/Completion.lean` (§2F).
  `adicMap I J g h` is the map of completions $`R^\wedge_I \to S^\wedge_J`$ induced, level by level, by a ring map
  $`g : R \to S`$ with $`g(I) \subseteq J`$. `unitEtLevel n` is the lemma that $`\varphi(d)`$ is a unit in $`A[1/d]/p^n`$;
  the definition of the Frobenius of $`A\langle 1/I\rangle`$ needs it, to send $`1/d`$ to $`1/\varphi(d)`$.
- **Why `(F.obj X).obj` and `(F.obj X).obj.M`?** `F.obj X` is an object of a full subcategory, `(F.obj X).obj` its
  underlying object. In the Frobenius versions that is a weak Frobenius module, a pair, and `.M` is its module.

## Part 1. The three theorems

**The setting.** All three theorems begin with

`{p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)`:

let $`p`$ be a prime, $`A`$ a commutative ring, and `P` a transversal regular prism structure on $`A`$ with $`I = (d)`$
principal. `P` consists of the Frobenius `P.φ`, the generator `P.d` of $`I`$ and proofs of the axioms (§2A;
deviations V1 $`I = (d)`$ with a chosen generator, V2 no base $`W(k)`$, V8 the δ-structure as a Frobenius lift). The
index set `P.Ass` is $`\mathrm{Ass}_A(A/(p,d))`$, in canonical bijection with the paper's
$`\mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})`$ (V4); the Lean files write `𝔓` or `q` for its elements and
`M_et` for $`M_{ét}`$.

**Theorem 3.23 uses the general definitions of §2C–2E with these values:**

| In the definitions | In Theorem 3.23 | Lean |
|---|---|---|
| a ring $`B`$ | $`A/p^nA`$ | `P.ModP n` |
| an element $`d \in B`$ | the image of $`d`$ | `P.dModP n` |
| an index type `ι` | $`\mathrm{Ass}`$ | `P.Ass` |
| a family of $`B`$-algebras $`T_i`$ | $`A_{L_\mathfrak{p}}/p^n`$ | `P.ALocModP n` |
| $`B[1/d]`$ and $`T_i[1/d]`$ | $`A\langle 1/I\rangle/p^n`$ and $`A_{L_\mathfrak{p}}\langle 1/I\rangle/p^n`$ (V3) | `Localization.Away (P.dModP n)`, `TInvD …` |
| Frobenius data `F` | all Frobenius maps induced by $`\varphi_A`$ | `P.frobData n` |

### 1a. Theorem 3.23, linear version

> **Theorem 3.23** (Primitive Purity at the finite level). Let $`(A,I)`$ be a transversal regular prism, and let $`n\in \mathbb{N}`$. There is a natural fully faithful functor
>
> ```math
> \mathcal{G}^{(\varphi)}_{(A,I),n} \longrightarrow \mathrm{Coh}^{(\varphi)}_{\mathrm{refl}}(A/p^nA),
> ```
>
> The functor preserves the Frobenius heights, and its composition with the tensor product functor $`\mathrm{Coh}^{(\varphi)}_{\mathrm{refl}}(A/p^nA) \to \mathcal{G}^{(\varphi)}_{(A,I),n}`$ is equal to the identity functor of $`\mathcal{G}^{(\varphi)}_{(A,I),n}`$.
>
> — *Theorem 3.23*, `Ogus.tex` lines 1915–1924

The superscript $`(\varphi)`$ means: read the statement either without Frobenius structures throughout (the linear
version, `primitivePurity`, below) or with them throughout (the Frobenius version, `primitivePurity_frobenius`,
§1b). “The functor preserves the Frobenius heights” belongs to the Frobenius version.

**Lean statement** ([`PrimitivePurity/Statements/Thm323.lean`, lines 31–45](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Statements/Thm323.lean#L31-L45)):

```lean
/-- **Theorem 3.23 (linear version).** -/
theorem primitivePurity {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
    (P : OrientedTransversalRegularPrism p A) (n : ℕ) :
    (∀ M : ModuleCat.{u} (P.ModP n), IsReflexive (P.dModP n) M →
        IsTuple (P.dModP n) (P.ALocModP n) ((baseChange (P.dModP n) (P.ALocModP n)).obj M)) ∧
    ∃ F : Tuple (P.dModP n) (P.ALocModP n) ⥤ CohRefl (P.dModP n),
      F.Full ∧ F.Faithful ∧
      ∃ η : F ⋙ (IsReflexive (P.dModP n)).ι ⋙ baseChange (P.dModP n) (P.ALocModP n) ≅
          (IsTuple (P.dModP n) (P.ALocModP n)).ι,
        ∀ X : Tuple (P.dModP n) (P.ALocModP n),
          Function.Injective (toInvert (P.dModP n) (F.obj X).obj ≫
              (ModuleCat.restrictScalars (toLoc (P.dModP n))).map (η.hom.app X).et).hom ∧
          Set.range (toInvert (P.dModP n) (F.obj X).obj ≫
              (ModuleCat.restrictScalars (toLoc (P.dModP n))).map (η.hom.app X).et).hom =
            intersectionSet (P.dModP n) (P.ALocModP n) X.obj :=
  ...  -- proof omitted here (Lean checks it)
```

**In words.** Let $`p`$ be a prime, $`(A, (d))`$ a transversal regular prism and $`n \in \mathbb{N}`$; write $`B = A/p^nA`$.

1. For every reflexive $`B`$-module $`M`$, the tuple $`(M[1/d];\ (M \otimes_B A_{L_\mathfrak{p}}/p^n,\ \text{canonical } \alpha_\mathfrak{p})_\mathfrak{p})`$ lies in $`\mathcal{G}_{(A,I),n}`$. So the tensor product functor $`\mathrm{Coh}_{\mathrm{refl}}(B) \to \mathcal{G}_{(A,I),n}`$ is defined.
2. There are a fully faithful functor $`F : \mathcal{G}_{(A,I),n} \to \mathrm{Coh}_{\mathrm{refl}}(B)`$ and a natural isomorphism $`\eta : (\text{tensor product}) \circ F \cong \mathrm{id}`$, both sides regarded as functors from $`\mathcal{G}_{(A,I),n}`$ to tuples,
3. such that for every tuple $`X = (M_{ét}; (M_\mathfrak{p}, \alpha_\mathfrak{p}))`$ the $`B`$-linear map $`F(X) \to F(X)[1/d] \to M_{ét}`$, $`m \mapsto \eta_X(1 \otimes m)`$, is injective with image $`M_{ét} \cap \prod M_\mathfrak{p}`$.

Clause 3 says that $`F`$ is the functor constructed in the proof (lines 1927–1928): $`F(X) = M_{ét} \cap \prod M_\mathfrak{p}`$. This is how the Lean statement reads the word “natural” (U1); without it, any fully faithful $`F`$
with clause 2 would do.

**Clause by clause.**

| Lean | Paper |
|---|---|
| `{p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]` | Let $`p`$ be a prime and $`A`$ a commutative ring, |
| `(P : OrientedTransversalRegularPrism p A) (n : ℕ) :` | “Let $`(A,I)`$ be a transversal regular prism, and let $`n \in \mathbb{N}`$” ($`I = (d)`$, V1; no base $`W(k)`$, V2; $`n = 0`$ allowed, U2). Then: |
| `(∀ M : ModuleCat.{u} (P.ModP n), IsReflexive (P.dModP n) M → IsTuple … ((baseChange (P.dModP n) (P.ALocModP n)).obj M)) ∧` | **(1)** “the tensor product functor $`\mathrm{Coh}_{\mathrm{refl}}(A/p^nA) \to \mathcal{G}_{(A,I),n}`$” is well defined: it sends every reflexive module to a tuple in $`\mathcal{G}_{(A,I),n}`$ (implicit in the paper); and |
| `∃ F : Tuple (P.dModP n) (P.ALocModP n) ⥤ CohRefl (P.dModP n), F.Full ∧ F.Faithful ∧` | **(2)** “there is a natural fully faithful functor $`\mathcal{G}_{(A,I),n} \to \mathrm{Coh}_{\mathrm{refl}}(A/p^nA)`$” |
| `∃ η : F ⋙ (IsReflexive (P.dModP n)).ι ⋙ baseChange (P.dModP n) (P.ALocModP n) ≅ (IsTuple (P.dModP n) (P.ALocModP n)).ι,` | “and its composition with the tensor product functor is equal to the identity functor”: a natural isomorphism $`\eta`$ from “$`F`$, then forget reflexivity, then tensor product” to “forget finite projectivity” (V5: equality of functors read as natural isomorphism) |
| `∀ X : Tuple (P.dModP n) (P.ALocModP n),` | **(3)** such that for every tuple $`X`$ |
| `Function.Injective (toInvert (P.dModP n) (F.obj X).obj ≫ (ModuleCat.restrictScalars (toLoc (P.dModP n))).map (η.hom.app X).et).hom ∧` | the map $`F(X) \to M_{ét}`$, $`m \mapsto \eta_X(1 \otimes m)`$ (first `toInvert`: $`m \mapsto 1 \otimes m`$; then the étale component of $`\eta_X`$, regarded as $`B`$-linear) is injective |
| `Set.range (…).hom = intersectionSet (P.dModP n) (P.ALocModP n) X.obj` | and its image is $`M_{ét} \cap \prod M_\mathfrak{p}`$ (`intersectionSet`, §2E; lines 1927–1928, U1) |

### 1b. Theorem 3.23, Frobenius version with heights

The paper's statement is the one quoted in §1a, read with $`\mathcal{G}^\varphi`$ and $`\mathrm{Coh}^\varphi_{\mathrm{refl}}`$.
All Frobenius structures are taken with respect to the Frobenius maps induced by $`\varphi_A`$ on $`A/p^n`$,
$`A_{L_\mathfrak{p}}/p^n`$ and their localizations at $`d`$ (`P.frobData n`, §2A).

**Lean statement** ([`PrimitivePurity/Statements/Thm323Frobenius.lean`, lines 32–49](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Statements/Thm323Frobenius.lean#L32-L49)):

```lean
/-- **Theorem 3.23 (Frobenius version, with heights).** -/
theorem primitivePurity_frobenius {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
    (P : OrientedTransversalRegularPrism p A) (n : ℕ) :
    (∀ M : WeakFrobMod (P.frobData n).φB (P.dModP n),
        IsReflexiveFrob (P.dModP n) (P.frobData n).φB M →
          IsFrobTuple (P.frobData n) ((baseChangeFrob (P.frobData n)).obj M)) ∧
    ∃ F : FrobTuple (P.frobData n) ⥤ CohReflFrob (P.dModP n) (P.frobData n).φB,
      F.Full ∧ F.Faithful ∧
      ∃ η : F ⋙ (IsReflexiveFrob (P.dModP n) (P.frobData n).φB).ι ⋙
          baseChangeFrob (P.frobData n) ≅ (IsFrobTuple (P.frobData n)).ι,
        (∀ X : FrobTuple (P.frobData n),
          Function.Injective (toInvert (P.dModP n) (F.obj X).obj.M ≫
              (ModuleCat.restrictScalars (toLoc (P.dModP n))).map (η.hom.app X).et.hom).hom ∧
          Set.range (toInvert (P.dModP n) (F.obj X).obj.M ≫
              (ModuleCat.restrictScalars (toLoc (P.dModP n))).map (η.hom.app X).et.hom).hom =
            intersectionSet (P.dModP n) (P.ALocModP n) X.obj.toWeakTuple) ∧
        ∀ (X : FrobTuple (P.frobData n)) (a b : ℤ), a ≤ b → X.HasHeight a b →
          HasHeight (P.frobData n).φB (P.dModP n) (F.obj X).obj a b :=
  ...  -- proof omitted here (Lean checks it)
```

**In words.** Clauses 1–3 of §1a, for Frobenius modules and Frobenius tuples:

1. for every reflexive Frobenius module $`(M, \varphi_M)`$ over $`A/p^n`$, the tensor product tuple, with the base-changed Frobenius structures, lies in $`\mathcal{G}^\varphi_{(A,I),n}`$;
2. there are a fully faithful functor $`F : \mathcal{G}^\varphi_{(A,I),n} \to \mathrm{Coh}^\varphi_{\mathrm{refl}}(A/p^nA)`$ and a natural isomorphism of Frobenius tuples $`\eta : (\text{tensor product}) \circ F \cong \mathrm{id}`$ (so each component of $`\eta_X`$ is Frobenius-equivariant),
3. such that, on underlying modules, $`F(X) \to M_{ét}`$, $`m \mapsto \eta_X(1 \otimes m)`$, is injective with image $`M_{ét} \cap \prod M_\mathfrak{p}`$;

and in addition

4. $`F`$ preserves Frobenius heights: for integers $`a \le b`$, if every $`M_\mathfrak{p}`$ of $`X`$ has Frobenius height in $`[a, b]`$, then so does $`F(X)`$.

**Clause by clause** (where it differs from §1a).

| Lean | Paper |
|---|---|
| `(∀ M : WeakFrobMod (P.frobData n).φB (P.dModP n), IsReflexiveFrob (P.dModP n) (P.frobData n).φB M → IsFrobTuple (P.frobData n) ((baseChangeFrob (P.frobData n)).obj M)) ∧` | **(1)** the tensor product functor $`\mathrm{Coh}^\varphi_{\mathrm{refl}}(A/p^nA) \to \mathcal{G}^\varphi_{(A,I),n}`$ is well defined |
| `∃ F : FrobTuple (P.frobData n) ⥤ CohReflFrob (P.dModP n) (P.frobData n).φB, F.Full ∧ F.Faithful ∧` | **(2)** a fully faithful functor $`\mathcal{G}^\varphi_{(A,I),n} \to \mathrm{Coh}^\varphi_{\mathrm{refl}}(A/p^nA)`$ |
| `∃ η : F ⋙ (IsReflexiveFrob (P.dModP n) (P.frobData n).φB).ι ⋙ baseChangeFrob (P.frobData n) ≅ (IsFrobTuple (P.frobData n)).ι,` | composition with the tensor product functor is isomorphic to the identity, as functors to Frobenius tuples (V5) |
| `(∀ X : FrobTuple (P.frobData n), Function.Injective (toInvert (P.dModP n) (F.obj X).obj.M ≫ … (η.hom.app X).et.hom).hom ∧ Set.range (…).hom = intersectionSet (P.dModP n) (P.ALocModP n) X.obj.toWeakTuple) ∧` | **(3)** as in §1a, on the underlying modules (`.M`, `.toWeakTuple`, and `.et.hom` for the map of modules under the étale component) (U1) |
| `∀ (X : FrobTuple (P.frobData n)) (a b : ℤ), a ≤ b → X.HasHeight a b → HasHeight (P.frobData n).φB (P.dModP n) (F.obj X).obj a b` | **(4)** “the functor preserves the Frobenius heights” (Def. 3.22, line 1910; Def. 3.1(3)). The hypothesis $`a \le b`$ is also part of `X.HasHeight`, hence redundant |

### 1c. Theorem 3.29, primitive purity at the infinite level

> **Theorem 3.29** (Primitive Purity at the infinite level). Let $`(A,I)`$ be a transversal regular prism. There is a natural faithful functor
>
> ```math
> \mathcal{G}^{\varphi}_{(A,I)} \longrightarrow \mathrm{Coh}^\varphi_{\mathrm{sat}}(A), \quad (M_{\text{ét}}; (M_\mathfrak{p}, \alpha_\mathfrak{p})) \longmapsto M.
> ```
>
> It satisfies the following properties:
>
> - The functor preserves the Frobenius heights.
>
> - The composition with the tensor product functor $`\mathrm{Coh}^\varphi(A)\to \mathrm{Coh}^\varphi(A\langle 1/I \rangle)`$ naturally sends $`M`$ onto $`M_{\text{ét}}`$.
>
> - For each $`\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})`$, there is a natural injection of Frobenius modules $`M\otimes_A A_{L_\mathfrak{p}}\hookrightarrow M_\mathfrak{p}`$, which becomes isomorphic after base changing to $`A_{L_\mathfrak{p}}\langle 1/I \rangle`$.
>
> — *Theorem 3.29*, `Ogus.tex` lines 2135–2148

> [!IMPORTANT]
> **The extra hypothesis of Theorem 3.29.**
>
> The Lean theorem assumes `(hφ : P.φ.Finite)`: the Frobenius $`\varphi_A : A \to A`$ is finite, i.e. $`A`$ is a finitely
> generated module over itself via $`\varphi_A`$. The paper does not assume this. For an arbitrary transversal regular
> prism the printed proof has two gaps. In Step 3 (lines 2189–2196 and 2202–2203), the construction of $`\varphi_M`$
> and the height bound identify the Frobenius pullback along $`\varphi_A`$ with the pullbacks along the Frobenius maps
> of $`A\langle 1/I\rangle`$ and $`A_{L_\mathfrak{p}}`$, on which $`\varphi_{M_{ét}}`$ and $`\varphi_{M_\mathfrak{p}}`$ are
> defined; at $`n = \infty`$ this identification needs an argument that is not given (erratum E19). In Step 5 (line 2228), $`M = \lim M_n`$ gives only $`M/pM \subseteq \bigcap_{n>0} \mathrm{Im}(M_n \to M_1)`$; the
> equality needs a Mittag-Leffler-type lifting property (erratum E20). Both steps can be completed when $`\varphi_A`$
> is finite, and the Lean proof does so (deviation V10). No counterexample to the theorem without the hypothesis is
> known.
>
> The hypothesis holds for framed regular prisms: by Proposition 2.8(i) (line 684) their Frobenius is finite and
> faithfully flat. It holds in particular for the Breuil–Kisin prism $`(\mathbb{Z}_p[[X]], (X - p))`$, $`\varphi(X) = X^p`$; the theorem
> `breuilKisin_φ_finite` in
> [`PrimitivePurity/Examples/BreuilKisinFiniteFrobenius.lean`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Examples/BreuilKisinFiniteFrobenius.lean) proves that $`1, X, \dots, X^{p-1}`$ generate
> $`\mathbb{Z}_p[[X]]`$ over itself via $`\varphi`$.

**Lean statement** ([`PrimitivePurity/Infinite/Statements/Thm329.lean`, lines 23–44](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Statements/Thm329.lean#L23-L44)):

```lean
/-- **Theorem 3.29, for finite `φ_A`.** A faithful height-preserving functor realizes a tuple as the
intersection in its étale component, with natural comparisons to the complete local pieces. -/
theorem primitivePurity_infinite {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
    (P : OrientedTransversalRegularPrism p A) (hφ : P.φ.Finite) :
    ∃ F : InfFrobTupleCat P ⥤ CohSatFrob P,
      F.Faithful ∧
      (∀ (X : InfFrobTupleCat P) (a b : ℤ), a ≤ b → X.HasHeight a b →
        HasHeight P.φ P.d (F.obj X).obj a b) ∧
      ∃ η : F ⋙ (IsSaturatedFrob P).ι ⋙ infEtBaseChange P ≅
          (IsInfFrobTuple P).ι ⋙ InfFrobTuple.etProjection P,
        (∀ X : InfFrobTupleCat P,
          Function.Injective (infEtComparison P (η.hom.app X)).hom ∧
          Set.range (infEtComparison P (η.hom.app X)).hom = infIntersectionSet X.obj) ∧
        ∀ q : P.Ass,
          ∃ ιq : F ⋙ (IsSaturatedFrob P).ι ⋙ infLocBaseChange P q ⟶
              (IsInfFrobTuple P).ι ⋙ InfFrobTuple.locProjection P q,
            ∀ X : InfFrobTupleCat P,
              Function.Injective (ιq.app X).hom ∧
              IsIso ((P.locOverlap q).map (ιq.app X)) ∧
              ((P.etOverlap q).map (η.hom.app X)).hom ≫ (X.obj.glue q).hom.hom =
                (infBaseChangeGlue P q).hom.app (F.obj X).obj.M ≫
                  ((P.locOverlap q).map (ιq.app X)).hom :=
  ...  -- proof omitted here (Lean checks it)
```

**In words.** Let $`(A, (d))`$ be a transversal regular prism whose Frobenius $`\varphi_A`$ is finite. There is a faithful
functor $`F : \mathcal{G}^\varphi_{(A,I)} \to \mathrm{Coh}^\varphi_{\mathrm{sat}}(A)`$ such that

1. $`F`$ preserves Frobenius heights: if every $`M_\mathfrak{p}`$ of $`X`$ has height in $`[a, b]`$, so does $`F(X)`$;
2. there is a natural isomorphism of Frobenius modules $`\eta_X : F(X) \otimes_A A\langle 1/I\rangle \cong M_{ét}`$;
3. the map $`F(X) \to M_{ét}`$, $`m \mapsto \eta_X(m \otimes 1)`$, is injective with image $`M_{ét} \cap \prod M_\mathfrak{p}`$ (so $`F(X)`$ is the module $`M`$ of the proof, line 2161);
4. for every $`\mathfrak{p}`$ there is a natural map of Frobenius modules $`\iota_\mathfrak{p} : F(X) \otimes_A A_{L_\mathfrak{p}} \to M_\mathfrak{p}`$ which is injective, becomes an isomorphism after base change to $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$, and is compatible there with $`\eta_X`$ and $`\alpha_\mathfrak{p}`$: $`\alpha_\mathfrak{p} \circ (\eta_X \otimes 1) = (\iota_\mathfrak{p} \otimes 1) \circ c`$, where $`c : (F(X) \otimes A\langle 1/I\rangle) \otimes A_{L_\mathfrak{p}}\langle 1/I\rangle \cong (F(X) \otimes A_{L_\mathfrak{p}}) \otimes A_{L_\mathfrak{p}}\langle 1/I\rangle`$ is the canonical isomorphism.

Items 3 and 4 make explicit what the paper's “natural” and “naturally sends $`M`$ onto $`M_{ét}`$” mean, in the way the
proof constructs these maps (U3, U4, U5). Remark 3.30 (refined versions) is not part of the formal statement.

**Clause by clause.**

| Lean | Paper |
|---|---|
| `{p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]` | Let $`p`$ be a prime and $`A`$ a commutative ring, |
| `(P : OrientedTransversalRegularPrism p A) (hφ : P.φ.Finite) :` | “Let $`(A,I)`$ be a transversal regular prism” (V1, V2, V8), **with $`\varphi_A`$ finite** (V10). Then: |
| `∃ F : InfFrobTupleCat P ⥤ CohSatFrob P, F.Faithful ∧` | “there is a natural faithful functor $`\mathcal{G}^\varphi_{(A,I)} \to \mathrm{Coh}^\varphi_{\mathrm{sat}}(A)`$” (lines 2137–2141) |
| `(∀ (X : InfFrobTupleCat P) (a b : ℤ), a ≤ b → X.HasHeight a b → HasHeight P.φ P.d (F.obj X).obj a b) ∧` | “the functor preserves the Frobenius heights” (line 2145; heights of tuples as in line 1910) |
| `∃ η : F ⋙ (IsSaturatedFrob P).ι ⋙ infEtBaseChange P ≅ (IsInfFrobTuple P).ι ⋙ InfFrobTuple.etProjection P,` | “the composition with the tensor product functor $`\mathrm{Coh}^\varphi(A) \to \mathrm{Coh}^\varphi(A\langle 1/I\rangle)`$ naturally sends $`M`$ onto $`M_{ét}`$” (line 2146): a natural isomorphism of Frobenius modules $`F(X) \otimes_A A\langle 1/I\rangle \cong M_{ét}`$ (U4; proof, line 2221) |
| `(∀ X : InfFrobTupleCat P, Function.Injective (infEtComparison P (η.hom.app X)).hom ∧ Set.range (infEtComparison P (η.hom.app X)).hom = infIntersectionSet X.obj) ∧` | $`F`$ is the functor of the proof: $`m \mapsto \eta_X(m \otimes 1)`$ is injective with image $`M_{ét} \cap \prod M_\mathfrak{p}`$ (U3; line 2161) |
| `∀ q : P.Ass, ∃ ιq : F ⋙ (IsSaturatedFrob P).ι ⋙ infLocBaseChange P q ⟶ (IsInfFrobTuple P).ι ⋙ InfFrobTuple.locProjection P q,` | “for each $`\mathfrak{p}`$, there is a natural … map of Frobenius modules $`M \otimes_A A_{L_\mathfrak{p}} \to M_\mathfrak{p}`$” (line 2147) |
| `∀ X : InfFrobTupleCat P, Function.Injective (ιq.app X).hom ∧` | which is injective (line 2147) |
| `IsIso ((P.locOverlap q).map (ιq.app X)) ∧` | “which becomes isomorphic after base changing to $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$” (line 2147) |
| `((P.etOverlap q).map (η.hom.app X)).hom ≫ (X.obj.glue q).hom.hom = (infBaseChangeGlue P q).hom.app (F.obj X).obj.M ≫ ((P.locOverlap q).map (ιq.app X)).hom` | and is compatible with $`\eta`$ and $`\alpha_\mathfrak{p}`$ over $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$: first $`\eta_X \otimes 1`$, then $`\alpha_\mathfrak{p}`$, equals first the canonical isomorphism, then $`\iota_\mathfrak{p} \otimes 1`$ (U5; proof, lines 2234–2237) |

## Part 2. The definitions the theorems use

This part is a reference: the definitions the three statements depend on, file by file, each with its code (copied
from the file, with a link to it), a reading in words (**Reads**) and its place in the paper. Entries marked
*plumbing* only name canonical maps and isomorphisms, or split a definition into named pieces for Lean's sake; their
types determine them, and their code is folded away.

Not shown: the proofs of the lemmas between the definitions (`comap_φ`, `pow_le_comap`, `etMap_comp_algebraMap`,
`id_hom`, `comp_et`, …), the `instance : Category …` declarations and the instance `isPrime_of_mem_minimalPrimes` of `Reflexive.lean`
(a prime minimal over $`d`$ is prime, needed to localize at it) (identities and composition of morphisms of
Frobenius modules and tuples are those of the underlying maps), and the private definitions and lemmas of
`BaseChangeFrob.lean`, which serve only the proof of `baseChangeGlue_comm`. Lean checks all of them.

### 2A. The prism and its local rings (Def. 2.6, Construction 2.15, Prop. 2.16)

> To explain, we recall that a given prism $`(A,I)`$ is called transversal if $`A/I`$ is $`p`$-torsionfree, and is called regular if $`A`$ is a regular ring.
>
> — *Introduction: transversal and regular prisms*, `Ogus.tex` line 447

> **Construction 2.15**. Let $`(A,I)`$ be a transversal regular prism.
>
> (1) For each prime ideal $`\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})`$, we let $`\mathcal{O}_{L_{\mathfrak{p}}}`$ be the $`p`$-completion of the localization $`\overline{A}_{\mathfrak{p}}`$, and let $`L_{\mathfrak{p}}`$ be the ring $`\mathcal{O}_{L_\mathfrak{p}}[1/p]`$.
>
> (2) By [stacks-project, Tag 05DZ] and the equality $`\overline{A}/p\overline{A}=A/(p,I)A`$, the closed immersion $`\mathrm{Spec}(\overline{A}) \to \mathrm{Spec}(A)`$ induces a natural bijection between the two sets of primes ideals
>
> ```math
> \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A}) \longrightarrow \mathrm{Ass}_A(\overline{A}/p\overline{A}),~\mathfrak{p} \longmapsto \mathfrak{P}.
> ```
>
> We let $`A_{L_\mathfrak{p}}`$ be the $`(p,I)`$-completion of the localization $`A_\mathfrak{P}`$.
>
> **Proposition 2.16**. Let $`(A,I)`$ be a transversal regular prism, and let $`n\in \mathbb{N}\cup\lbrace \infty\rbrace`$.
>
> (i) The natural map $`\overline{A}/p^n\overline{A} \longrightarrow \prod_{\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})} \mathcal{O}_{L_\mathfrak{p}}/p^n\mathcal{O}_{L_\mathfrak{p}}`$ is an injection. When $`n=\infty`$ the target is a finite product of complete discrete valuation rings $`\mathcal{O}_{L_\mathfrak{p}}`$ of mixed characteristic $`(0,p)`$.
>
> (ii) For each $`\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})`$, the pair $`(A_{L_\mathfrak{p}}, IA_{L_\mathfrak{p}})`$ naturally admits a structure of a regular prism over $`\mathcal{O}_{L_\mathfrak{p}}`$ that is compatible with $`(A,I)`$. Moreover, the canonical map $`A/p^nA\longrightarrow \prod_{\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})} A_{L_\mathfrak{p}}/p^nA_{L_\mathfrak{p}}`$ is an injection.
>
> — *Construction 2.15 and Proposition 2.16*, `Ogus.tex` lines 887–912

*Variables of the declarations below* ([`PrimitivePurity/Defs/Prism.lean`, lines 60–61](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L60-L61)):

```lean
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
  (P : OrientedTransversalRegularPrism p A)
```

#### `OrientedTransversalRegularPrism`

[`PrimitivePurity/Defs/Prism.lean`, lines 38–56](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L38-L56) · Paper: line 447; Def. 2.6(i), line 639; [BS22, Def. 3.2]

```lean
/-- An **oriented transversal regular prism** `(A, (d))`. -/
structure OrientedTransversalRegularPrism (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] where
  /-- The Frobenius lift `φ` (equivalently, the `δ`-structure). -/
  φ : A →+* A
  frobenius_lift : ∀ a : A, (p : A) ∣ φ a - a ^ p
  /-- The chosen generator of `I`. -/
  d : A
  /-- `A` is a regular (in particular noetherian) ring. -/
  regular : IsRegularRing A
  /-- `A` is `p`-torsionfree. -/
  p_regular : IsSMulRegular A (p : A)
  /-- `I = (d)` is an invertible ideal (an effective Cartier divisor). -/
  d_regular : IsSMulRegular A d
  /-- `A` is `(p, I)`-adically complete. -/
  complete : IsAdicComplete (Ideal.span {(p : A), d}) A
  /-- `p ∈ I + φ(I)A`. -/
  distinguished : (p : A) ∈ Ideal.span {d, φ d}
  /-- Transversal: `A/I` is `p`-torsionfree. -/
  transversal : IsSMulRegular (A ⧸ Ideal.span {d}) (Ideal.Quotient.mk (Ideal.span {d}) (p : A))
```

**Reads:** a transversal regular prism $`(A, I)`$ with $`I = (d)`$ principal and a chosen generator $`d`$ (V1). The fields: a ring endomorphism $`\varphi`$ of $`A`$ with $`p \mid \varphi(a) - a^p`$ for all $`a`$ (a Frobenius lift; since $`A`$ is $`p`$-torsionfree this is the same as a δ-structure, V8); the element $`d`$; $`A`$ is regular (in particular noetherian); $`p`$ and $`d`$ are nonzerodivisors on $`A`$; $`A`$ is $`(p, d)`$-adically complete; $`p \in (d, \varphi(d))`$ (the prism condition $`p \in I + \varphi(I)A`$); $`p`$ is a nonzerodivisor on $`A/d`$ (transversality).

**Note:** No map from $`W(k)`$ is required (V2). For noetherian $`A`$, derived $`(p,I)`$-completeness is classical $`(p,d)`$-adic completeness; boundedness of the prism follows from transversality.

#### `Ass`

[`PrimitivePurity/Defs/Prism.lean`, lines 65–67](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L65-L67) · Paper: lines 895–898

```lean
/-- The index set `Ass_A(Ā/pĀ)`, with `Ā/pĀ = A/(p, d)`; it is in canonical bijection with
`Ass_{Ā}(Ā/pĀ)` (Construction 2.15(2), Stacks 05DZ) — deviation V4. -/
abbrev Ass : Type u := associatedPrimes A (A ⧸ Ideal.span {(p : A), P.d})
```

**Reads:** the index set: the associated primes $`\mathfrak{P}`$ of the $`A`$-module $`A/(p, d)`$. An element is a pair (an ideal, a proof that it is associated); `(𝔓 : Ideal A)` is the ideal.

**Note:** V4: the paper indexes by $`\mathfrak{p} \in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})`$, $`\overline{A} = A/I`$; Construction 2.15(2) gives the bijection $`\mathfrak{p} \mapsto \mathfrak{P}`$.

#### `locIdeal`

[`PrimitivePurity/Defs/Prism.lean`, lines 69–72](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L69-L72) · Paper: line 899

```lean
/-- The ideal `(p, d)` of `A_𝔓`. -/
abbrev locIdeal (𝔓 : P.Ass) : Ideal (Localization.AtPrime (𝔓 : Ideal A)) :=
  Ideal.span {(p : Localization.AtPrime (𝔓 : Ideal A)),
    algebraMap A (Localization.AtPrime (𝔓 : Ideal A)) P.d}
```

**Reads:** the ideal $`(p, d)`$ of $`A_\mathfrak{P}`$.

#### `ALoc`

[`PrimitivePurity/Defs/Prism.lean`, lines 74–76](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L74-L76) · Paper: Construction 2.15(2), line 899

```lean
/-- `A_{L_𝔭}`: the `(p, d)`-adic completion of `A_𝔓` (Construction 2.15(2)). -/
abbrev ALoc (𝔓 : P.Ass) : Type u :=
  AdicCompletion (P.locIdeal 𝔓) (Localization.AtPrime (𝔓 : Ideal A))
```

**Reads:** $`A_{L_\mathfrak{p}}`$: the $`(p, d)`$-adic completion of $`A_\mathfrak{P}`$.

**Note:** $`A_\mathfrak{P}`$ is noetherian, so the paper's derived completion (line 519) is the classical one used here.

#### `φLocal`

[`PrimitivePurity/Defs/Prism.lean`, lines 106–109](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L106-L109) · Paper: proof of Prop. 2.16, lines 922–924

```lean
/-- The Frobenius of `A_𝔓`. -/
noncomputable def φLocal (𝔓 : P.Ass) :
    Localization.AtPrime (𝔓 : Ideal A) →+* Localization.AtPrime (𝔓 : Ideal A) :=
  Localization.localRingHom _ _ P.φ (P.comap_φ 𝔓)
```

**Reads:** the Frobenius of $`A_\mathfrak{P}`$, $`a/s \mapsto \varphi(a)/\varphi(s)`$; well defined because $`\varphi^{-1}(\mathfrak{P}) = \mathfrak{P}`$ (lemma `comap_φ`).

#### `φALoc`

[`PrimitivePurity/Defs/Prism.lean`, lines 154–161](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L154-L161) · Paper: Prop. 2.16(ii), line 909; proof, lines 922–925

```lean
/-- The Frobenius of `A_{L_𝔭}`: the extension of `φ_{A_𝔓}` to the `(p, d)`-adic completion. It is the
unique ring endomorphism compatible with `φ_A` and a Frobenius lift on all of `A_{L_𝔭}`
(`CompletedFrobenius.lean`), i.e. the `δ`-structure of Prop. 2.16(ii) (deviation V9). -/
noncomputable def φALoc (𝔓 : P.Ass) : P.ALoc 𝔓 →+* P.ALoc 𝔓 :=
  AdicCompletion.liftRingHom (P.locIdeal 𝔓)
    (fun n => (Ideal.quotientMap (P.locIdeal 𝔓 ^ n) (P.φLocal 𝔓) (P.pow_le_comap 𝔓 n)).comp
      (AdicCompletion.evalₐ (P.locIdeal 𝔓) n : P.ALoc 𝔓 →+* _))
    (fun hle => P.φALoc_compat 𝔓 hle)
```

**Reads:** the Frobenius of $`A_{L_\mathfrak{p}}`$: the extension of `φLocal` to the completion; at each level $`A_\mathfrak{P}/(p,d)^k`$ it is the map induced by `φLocal`.

**Note:** V9: the paper takes the unique δ-structure of $`A_{L_\mathfrak{p}}`$ compatible with $`A`$ ([BS22, Lem. 2.18]). §2B proves that `φALoc` is the unique ring endomorphism compatible with $`\varphi_A`$ and that it is a Frobenius lift.

#### `ModP`

[`PrimitivePurity/Defs/Prism.lean`, lines 174–177](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L174-L177)

```lean
/-- `A/pⁿA`. -/
@[nolint unusedArguments]
abbrev ModP (_P : OrientedTransversalRegularPrism p A) (n : ℕ) : Type u :=
  A ⧸ Ideal.span {(p : A) ^ n}
```

**Reads:** $`A/p^nA`$.

#### `dModP`

[`PrimitivePurity/Defs/Prism.lean`, lines 179–180](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L179-L180)

```lean
/-- The image of `d` in `A/pⁿA`. -/
abbrev dModP (n : ℕ) : P.ModP n := Ideal.Quotient.mk _ P.d
```

**Reads:** the image of $`d`$ in $`A/p^nA`$.

#### `ALocModP`

[`PrimitivePurity/Defs/Prism.lean`, lines 182–184](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L182-L184)

```lean
/-- `A_{L_𝔭}/pⁿ`. -/
abbrev ALocModP (n : ℕ) (𝔓 : P.Ass) : Type u :=
  P.ALoc 𝔓 ⧸ Ideal.span {(p : P.ALoc 𝔓) ^ n}
```

**Reads:** $`A_{L_\mathfrak{p}}/p^n`$.

**`modPMap`** · *plumbing* · [`PrimitivePurity/Defs/Prism.lean`, lines 186–191](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L186-L191)  
The canonical map $`A/p^n \to A_{L_\mathfrak{p}}/p^n`$.

<details><summary>Lean code</summary>

```lean
/-- The canonical map `A/pⁿ → A_{L_𝔭}/pⁿ`. -/
noncomputable def modPMap (n : ℕ) (𝔓 : P.Ass) : P.ModP n →+* P.ALocModP n 𝔓 :=
  Ideal.quotientMap _ (algebraMap A (P.ALoc 𝔓)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      map_natCast]
    exact Ideal.mem_span_singleton_self _)
```

</details>

**`instance : Algebra (P.ModP n) (P.ALocModP n 𝔓)`** · *plumbing* · [`PrimitivePurity/Defs/Prism.lean`, lines 193–194](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L193-L194)  
Makes $`A_{L_\mathfrak{p}}/p^n`$ an $`A/p^n`$-algebra via `modPMap`.

<details><summary>Lean code</summary>

```lean
noncomputable instance (n : ℕ) (𝔓 : P.Ass) : Algebra (P.ModP n) (P.ALocModP n 𝔓) :=
  (P.modPMap n 𝔓).toAlgebra
```

</details>

#### `φModP`

[`PrimitivePurity/Defs/Prism.lean`, lines 196–201](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L196-L201)

```lean
/-- The Frobenius of `A/pⁿ`. -/
noncomputable def φModP (n : ℕ) : P.ModP n →+* P.ModP n :=
  Ideal.quotientMap _ P.φ (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      map_natCast]
    exact Ideal.mem_span_singleton_self _)
```

**Reads:** the Frobenius of $`A/p^n`$ induced by $`\varphi`$.

#### `φALocModP`

[`PrimitivePurity/Defs/Prism.lean`, lines 203–208](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L203-L208)

```lean
/-- The Frobenius of `A_{L_𝔭}/pⁿ`. -/
noncomputable def φALocModP (n : ℕ) (𝔓 : P.Ass) : P.ALocModP n 𝔓 →+* P.ALocModP n 𝔓 :=
  Ideal.quotientMap _ (P.φALoc 𝔓) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      map_natCast]
    exact Ideal.mem_span_singleton_self _)
```

**Reads:** the Frobenius of $`A_{L_\mathfrak{p}}/p^n`$ induced by `φALoc`.

**`isUnit_φ_d`** (lemma) · *plumbing* · [`PrimitivePurity/Defs/Prism.lean`, lines 218–221](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L218-L221)  
If $`g : A \to S`$ kills $`p^n`$ and $`g(d)`$ is a unit, then $`g(\varphi(d))`$ is a unit ($`\varphi(d) = d^p + pc`$ and $`g(p)`$ is nilpotent).

<details><summary>Lean code</summary>

```lean
/-- If `g : A → S` kills `pⁿ` and `g d` is a unit, then `g (φ d)` is a unit:
`φ(d) = dᵖ + p c` and `g p` is nilpotent. -/
lemma isUnit_φ_d {S : Type u} [CommRing S] (g : A →+* S) (n : ℕ) (hn : g ((p : A) ^ n) = 0)
    (hd : IsUnit (g P.d)) : IsUnit (g (P.φ P.d)) :=
  ...  -- proof omitted here (Lean checks it)
```

</details>

#### `φModPLoc`

[`PrimitivePurity/Defs/Prism.lean`, lines 228–240](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L228-L240)

```lean
/-- The Frobenius of `(A/pⁿ)[1/d]` (`= A⟨1/I⟩/pⁿ`, deviation V3). -/
noncomputable def φModPLoc (n : ℕ) :
    Localization.Away (P.dModP n) →+* Localization.Away (P.dModP n) :=
  Localization.awayLift (frobToLoc (P.φModP n) (P.dModP n)) (P.dModP n) (by
    have hu : IsUnit (((toLoc (P.dModP n)).comp
        (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n}))) P.d) := by
      rw [RingHom.comp_apply]; exact IsLocalization.Away.algebraMap_isUnit (P.dModP n)
    have h := P.isUnit_φ_d ((toLoc (P.dModP n)).comp
      (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n}))) n (by simp) hu
    convert h using 1
    rw [frobToLoc]
    simp only [RingHom.comp_apply]
    rw [φModP, Ideal.quotientMap_mk])
```

**Reads:** the Frobenius of $`(A/p^n)[1/d]`$, which plays $`A\langle 1/I\rangle/p^n`$ (V3): the extension of `φModP`, sending $`1/d`$ to $`1/\varphi(d)`$. The `by` block proves that $`\varphi(d)`$ is a unit there (by `isUnit_φ_d`).

#### `φALocModPLoc`

[`PrimitivePurity/Defs/Prism.lean`, lines 242–258](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L242-L258)

```lean
/-- The Frobenius of `(A_{L_𝔭}/pⁿ)[1/d]` (`= A_{L_𝔭}⟨1/I⟩/pⁿ`, deviation V3). -/
noncomputable def φALocModPLoc (n : ℕ) (𝔓 : P.Ass) :
    TInvD (P.dModP n) (P.ALocModP n) 𝔓 →+* TInvD (P.dModP n) (P.ALocModP n) 𝔓 :=
  Localization.awayLift ((locMap (P.dModP n) (P.ALocModP n) 𝔓).comp (P.φALocModP n 𝔓))
    (algebraMap (P.ModP n) (P.ALocModP n 𝔓) (P.dModP n)) (by
      have hu : IsUnit ((((locMap (P.dModP n) (P.ALocModP n) 𝔓).comp
          (algebraMap (P.ModP n) (P.ALocModP n 𝔓))).comp
            (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n}))) P.d) := by
        rw [RingHom.comp_apply, RingHom.comp_apply]
        exact IsLocalization.Away.algebraMap_isUnit _
      have h := P.isUnit_φ_d (((locMap (P.dModP n) (P.ALocModP n) 𝔓).comp
          (algebraMap (P.ModP n) (P.ALocModP n 𝔓))).comp
            (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n}))) n (by simp) hu
      convert h using 1
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply (P.φALocModP n 𝔓), ← P.algebraMap_comp_φModP n 𝔓,
        RingHom.comp_apply, φModP, Ideal.quotientMap_mk])
```

**Reads:** the Frobenius of $`(A_{L_\mathfrak{p}}/p^n)[1/d]`$, which plays $`A_{L_\mathfrak{p}}\langle 1/I\rangle/p^n`$ (V3), by the same argument.

#### `frobData`

[`PrimitivePurity/Defs/Prism.lean`, lines 260–281](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Prism.lean#L260-L281)

```lean
/-- The Frobenius data of `(A/pⁿ, d, (A_{L_𝔭}/pⁿ)_𝔭)`, all induced by `φ_A`. -/
noncomputable def frobData (n : ℕ) : FrobData (P.dModP n) (P.ALocModP n) where
  φB := P.φModP n
  φT := P.φALocModP n
  φet := P.φModPLoc n
  φTet := P.φALocModPLoc n
  toLoc_comp := by
    rw [φModPLoc, Localization.awayLift, IsLocalization.Away.lift_comp]
  algebraMap_comp := P.algebraMap_comp_φModP n
  etMap_comp 𝔓 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (P.dModP n))
    have h₁ : (P.φModPLoc n).comp (toLoc (P.dModP n)) = (toLoc (P.dModP n)).comp (P.φModP n) := by
      rw [φModPLoc, Localization.awayLift, IsLocalization.Away.lift_comp]
    have h₂ : (P.φALocModPLoc n 𝔓).comp (locMap (P.dModP n) (P.ALocModP n) 𝔓) =
        (locMap (P.dModP n) (P.ALocModP n) 𝔓).comp (P.φALocModP n 𝔓) := by
      rw [φALocModPLoc, Localization.awayLift, IsLocalization.Away.lift_comp]
    have h₃ := etMap_comp_algebraMap (P.dModP n) (P.ALocModP n) 𝔓
    rw [RingHom.comp_assoc, h₁, ← RingHom.comp_assoc, h₃, RingHom.comp_assoc,
      P.algebraMap_comp_φModP n 𝔓, ← RingHom.comp_assoc, ← h₂, RingHom.comp_assoc,
      RingHom.comp_assoc, ← h₃]
  locMap_comp 𝔓 := by
    rw [φALocModPLoc, Localization.awayLift, IsLocalization.Away.lift_comp]
```

**Reads:** collects the four Frobenius maps above as a `FrobData` (§2E), with the proofs that they commute with the structure maps. In the Frobenius version of Theorem 3.23 every Frobenius structure is taken with respect to these maps.

### 2B. The Frobenius of $`A_{L_\mathfrak{p}}`$ is the right one (Prop. 2.16(ii))

These theorems, proved in `CompletedFrobenius.lean`, characterize `φALoc`: it is the Frobenius of the paper's
Proposition 2.16(ii). The statements of Theorems 3.23 and 3.29 do not use them; they show that the definition
`φALoc` is the intended one.

*Variables of the declarations below* ([`PrimitivePurity/Defs/CompletedFrobenius.lean`, lines 65–66](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/CompletedFrobenius.lean#L65-L66)):

```lean
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
  (P : OrientedTransversalRegularPrism p A) (q : P.Ass)
```

*Abbreviations used from here on in the file: `C` is $`A_{L_\mathfrak{p}}`$ and `φc` its Frobenius* ([`PrimitivePurity/Defs/CompletedFrobenius.lean`, lines 100–104](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/CompletedFrobenius.lean#L100-L104)):

```lean
local notation "S₀" => Localization.AtPrime (q : Ideal A)
local notation "J" => P.locIdeal q
local notation "C" => P.ALoc q
local notation "φs" => P.φLocal q
local notation "φc" => P.φALoc q
```

#### `φALoc_existsUnique` (theorem)

[`PrimitivePurity/Defs/CompletedFrobenius.lean`, lines 68–71](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/CompletedFrobenius.lean#L68-L71) · Paper: line 909; lines 922–925

```lean
/-- `φ_{A_{L_𝔭}}` is the unique ring endomorphism of `A_{L_𝔭}` compatible with `φ_A`. -/
theorem φALoc_existsUnique :
    ∃! ψ : P.ALoc q →+* P.ALoc q, ∀ a : A,
      ψ (algebraMap A _ a) = algebraMap A _ (P.φ a) :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** `φALoc` is the unique ring endomorphism of $`A_{L_\mathfrak{p}}`$ that agrees with $`\varphi`$ on (the image of) $`A`$. No continuity is assumed of the competitors.

#### `eq_φALoc_iff` (theorem)

[`PrimitivePurity/Defs/CompletedFrobenius.lean`, lines 91–93](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/CompletedFrobenius.lean#L91-L93)

```lean
/-- A ring endomorphism of `A_{L_𝔭}` equals `φ_{A_{L_𝔭}}` iff it is compatible with `φ_A`. -/
theorem eq_φALoc_iff (ψ : P.ALoc q →+* P.ALoc q) :
    ψ = P.φALoc q ↔ ∀ a : A, ψ (algebraMap A _ a) = algebraMap A _ (P.φ a) :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** a ring endomorphism of $`A_{L_\mathfrak{p}}`$ equals `φALoc` if and only if it agrees with $`\varphi`$ on $`A`$.

#### `isSMulRegular_p_ALoc` (theorem)

[`PrimitivePurity/Defs/CompletedFrobenius.lean`, lines 130–131](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/CompletedFrobenius.lean#L130-L131)

```lean
/-- `A_{L_𝔭}` is `p`-torsionfree. -/
theorem isSMulRegular_p_ALoc : IsSMulRegular C (p : C) :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** $`A_{L_\mathfrak{p}}`$ is $`p`$-torsionfree.

#### `φALoc_frobenius_lift` (theorem)

[`PrimitivePurity/Defs/CompletedFrobenius.lean`, lines 135–136](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/CompletedFrobenius.lean#L135-L136)

```lean
/-- `φ_{A_{L_𝔭}}` is a Frobenius lift on all of `A_{L_𝔭}` (not only on the image of `A`). -/
theorem φALoc_frobenius_lift (x : C) : (p : C) ∣ (φc) x - x ^ p :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** $`p \mid \varphi(x) - x^p`$ for every $`x \in A_{L_\mathfrak{p}}`$ (not only for $`x`$ coming from $`A`$).

#### `existsUnique_δ_ALoc` (theorem)

[`PrimitivePurity/Defs/CompletedFrobenius.lean`, lines 175–176](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/CompletedFrobenius.lean#L175-L176)

```lean
/-- The `δ`-structure of `A_{L_𝔭}`: every element has a unique `δ`-value for `φ_{A_{L_𝔭}}`. -/
theorem existsUnique_δ_ALoc (x : C) : ∃! t : C, (φc) x = x ^ p + p * t :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** every $`x`$ has a unique $`\delta(x)`$ with $`\varphi(x) = x^p + p\,\delta(x)`$: the δ-structure of $`A_{L_\mathfrak{p}}`$.

### 2C. Frobenius modules and heights (Def. 3.1)

> **Definition 3.1**. Let $`(A,I)`$ be a prism, let $`n\in \mathbb{N}`$, and let $`a\leq b`$ be two integers. Let $`A'`$ be any of the rings in the collection $`\lbrace A, A\langle 1/I \rangle, A/p^nA, A/p^nA[1/I]\rbrace`$.
>
> (1) A *weak Frobenius module over $`A'`$* is a pair $`(M,\varphi_M)`$, where $`M`$ is an $`A'`$-module, and $`\varphi_M`$ is an $`A'[1/I]`$-linear map $`\varphi_A^*M[1/I] \to M[1/I]`$. We also require $`M`$ to be finitely generated if $`A`$ is a noetherian ring.
>
> (2) A weak Frobenius module $`(M,\varphi_M)`$ over $`A'`$ is called a *Frobenius module over $`A'`$* if the map $`\varphi_M`$ is an isomorphism.
>
> (3) An $`I`$-torsionfree Frobenius module $`(M,\varphi_M)`$ over $`A'`$ has *Frobenius height in $`[a,b]`$* if there are containments of $`A'`$-submodules in $`M[1/I]`$ (Footnote: Note that the condition is trivially satisfied for any $`a,b`$ if $`A'`$ is either $`A\langle 1/I \rangle`$ of $`A/p^nA[1/I]`$.)
>
> ```math
> I^b\cdot M \subseteq \varphi_M(\varphi_A^*M)) \subseteq I^a\cdot M.
> ```
>
> We use $`\mathrm{Coh}^{w\varphi}(A')`$ to denote the category of weak Frobenius modules over $`A'`$, use $`\mathrm{Coh}^\varphi(A')`$ to denote the subcategory of Frobenius modules over $`A'`$, and use $`\mathrm{Coh}^{\varphi, [a,b]}(A')`$ to denote the subcategory of $`I`$-torsionfree Frobenius modules of Frobenius height $`[a,b]`$.
>
> — *Definition 3.1*, `Ogus.tex` lines 1407–1422

*Variables of the declarations below* ([`PrimitivePurity/Defs/FrobeniusModule.lean`, line 43](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L43-L43)):

```lean
variable {R : Type u} [CommRing R] (φ : R →+* R) (d : R)
```

Definition 3.1 is stated once, for any
commutative ring $`R`$ with an endomorphism $`\varphi`$ and an element $`d`$; the theorems use it for $`A`$, $`A/p^n`$,
$`A_{L_\mathfrak{p}}`$, $`A_{L_\mathfrak{p}}/p^n`$, their localizations at $`d`$, and the completed rings of §2F.
Definition 3.1(1) requires $`M`$ to be finitely generated when $`A`$ is noetherian, which is always the case here ($`A`$ is
regular); so `IsWeakFrobenius`, `IsFrobenius` and `HasHeight` include finite generation, while the ambient pairs
`WeakFrobMod` do not.

**`toLoc`** · *plumbing* · [`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 45–47](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L45-L47)  
$`R \to R[1/d]`$.

<details><summary>Lean code</summary>

```lean
/-- `R → R[1/d]`. -/
noncomputable abbrev toLoc : R →+* Localization.Away d :=
  algebraMap R (Localization.Away d)
```

</details>

**`frobToLoc`** · *plumbing* · [`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 49–51](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L49-L51)  
$`R \xrightarrow{\varphi} R \to R[1/d]`$; base change along it is $`M \mapsto \varphi^{\ast}M[1/d]`$.

<details><summary>Lean code</summary>

```lean
/-- `R →φ R → R[1/d]`; extending scalars along it is `M ↦ φ^*M[1/d]`. -/
noncomputable abbrev frobToLoc : R →+* Localization.Away d :=
  (toLoc d).comp φ
```

</details>

#### `invert`

[`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 53–55](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L53-L55)

```lean
/-- `M ↦ M[1/d] = R[1/d] ⊗_R M`. -/
noncomputable abbrev invert : ModuleCat.{u} R ⥤ ModuleCat.{u} (Localization.Away d) :=
  ModuleCat.extendScalars (toLoc d)
```

**Reads:** the functor $`M \mapsto M[1/d] = R[1/d] \otimes_R M`$.

#### `frobPullbackInvert`

[`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 57–59](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L57-L59)

```lean
/-- `M ↦ φ^*M[1/d] = R[1/d] ⊗_{R, φ} M`. -/
noncomputable abbrev frobPullbackInvert : ModuleCat.{u} R ⥤ ModuleCat.{u} (Localization.Away d) :=
  ModuleCat.extendScalars (frobToLoc φ d)
```

**Reads:** the functor $`M \mapsto \varphi^{\ast}M[1/d] = R[1/d] \otimes_{R,\varphi} M`$ (V6).

#### `WeakFrobMod`

[`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 61–68](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L61-L68) · Paper: Def. 3.1(1), lines 1412–1413

```lean
/-- The ambient pairs of Definition 3.1(1): an `R`-module `M` together with an `R[1/d]`-linear map
`φ_M : φ^*M[1/d] → M[1/d]`. No finiteness is imposed here; the weak Frobenius modules of the source
(finitely generated, since `A` is noetherian in Theorems 3.23 and 3.29) are the pairs with `IsWeakFrobenius`. -/
structure WeakFrobMod where
  /-- The underlying `R`-module. -/
  M : ModuleCat.{u} R
  /-- The Frobenius structure `φ_M : φ^*M[1/d] → M[1/d]`. -/
  frob : (frobPullbackInvert φ d).obj M ⟶ (invert d).obj M
```

**Reads:** a pair $`(M, \varphi_M)`$: an $`R`$-module $`M`$ and an $`R[1/d]`$-linear map $`\varphi_M : \varphi^{\ast}M[1/d] \to M[1/d]`$. No finiteness condition (see `IsWeakFrobenius`).

**Note:** The direction of $`\varphi_M`$ is that of line 1412.

#### `WeakFrobMod.Hom`

[`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 74–79](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L74-L79)

```lean
/-- Morphisms of weak Frobenius modules: linear maps compatible with the Frobenius structures. -/
@[ext]
structure Hom (X Y : WeakFrobMod φ d) where
  /-- The underlying linear map. -/
  hom : X.M ⟶ Y.M
  comm : (frobPullbackInvert φ d).map hom ≫ Y.frob = X.frob ≫ (invert d).map hom
```

**Reads:** morphisms: $`R`$-linear maps $`f : M \to N`$ with $`\varphi_N \circ \varphi^{\ast}f[1/d] = f[1/d] \circ \varphi_M`$.

#### `IsWeakFrobenius`

[`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 98–100](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L98-L100) · Paper: lines 1412–1413

```lean
/-- Definition 3.1(1), for noetherian `A` (as in Theorems 3.23 and 3.29): a weak Frobenius module is a pair
whose underlying module is finitely generated. -/
def IsWeakFrobenius : ObjectProperty (WeakFrobMod φ d) := fun X => Module.Finite R X.M
```

**Reads:** Def. 3.1(1) for noetherian $`A`$: $`M`$ is finitely generated. (Not used by the theorems.)

#### `IsFrobenius`

[`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 102–105](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L102-L105) · Paper: lines 1413–1414

```lean
/-- Definition 3.1(2), for noetherian `A` (as in Theorems 3.23 and 3.29): a Frobenius module is a weak
Frobenius module (finitely generated) whose `φ_M` is an isomorphism. -/
def IsFrobenius : ObjectProperty (WeakFrobMod φ d) := fun X =>
  Module.Finite R X.M ∧ IsIso X.frob
```

**Reads:** Def. 3.1(2): $`M`$ is finitely generated and $`\varphi_M`$ is an isomorphism.

**`toInvert`** · *plumbing* · [`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 107–110](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L107-L110)  
$`m \mapsto 1 \otimes m`$, $`M \to M[1/d]`$, as an $`R`$-linear map.

<details><summary>Lean code</summary>

```lean
/-- `m ↦ 1 ⊗ m`, `M → M[1/d]`. -/
noncomputable abbrev toInvert (M : ModuleCat.{u} R) :
    M ⟶ (ModuleCat.restrictScalars (toLoc d)).obj ((invert d).obj M) :=
  (ModuleCat.extendRestrictScalarsAdj (toLoc d)).unit.app M
```

</details>

#### `frobImage`

[`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 112–117](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L112-L117) · Paper: line 1418

```lean
/-- `φ_M(φ^*M) ⊆ M[1/d]`: the `R`-submodule spanned by the elements `φ_M(1 ⊗ m)`, which is the
image of `φ^*M → φ^*M[1/d] → M[1/d]`. -/
noncomputable def frobImage (X : WeakFrobMod φ d) :
    Submodule R ((ModuleCat.restrictScalars (toLoc d)).obj ((invert d).obj X.M)) :=
  Submodule.span R (Set.range fun m : X.M =>
    X.frob ((ModuleCat.extendRestrictScalarsAdj (frobToLoc φ d)).unit.app X.M m))
```

**Reads:** $`\varphi_M(\varphi^{\ast}M) \subseteq M[1/d]`$: the $`R`$-submodule spanned by the elements $`\varphi_M(1 \otimes m)`$, $`m \in M`$, i.e. the image of $`\varphi^{\ast}M \to \varphi^{\ast}M[1/d] \to M[1/d]`$.

**`dUnit`** · *plumbing* · [`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 119–121](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L119-L121)  
$`d`$ as a unit of $`R[1/d]`$, so that $`d^a`$ makes sense for $`a \in \mathbb{Z}`$.

<details><summary>Lean code</summary>

```lean
/-- The image of `d` in `R[1/d]`, as a unit. -/
noncomputable def dUnit : (Localization.Away d)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit d).unit
```

</details>

#### `HasHeight`

[`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 123–132](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L123-L132) · Paper: lines 1415–1419

```lean
/-- Definition 3.1(3): for integers `a ≤ b`, a `d`-torsionfree Frobenius module `X` has Frobenius
height in `[a, b]` if `d^b M ⊆ φ_M(φ^*M) ⊆ d^a M` as `R`-submodules of `M[1/d]`. -/
def HasHeight (X : WeakFrobMod φ d) (a b : ℤ) : Prop :=
  a ≤ b ∧ IsFrobenius φ d X ∧ IsSMulRegular X.M d ∧
    (∀ m : X.M, ((dUnit d ^ b : (Localization.Away d)ˣ) : Localization.Away d) •
        (toInvert d X.M m : (invert d).obj X.M) ∈ frobImage φ d X) ∧
    ∀ x ∈ frobImage φ d X, ∃ m : X.M,
      (x : (invert d).obj X.M) =
        ((dUnit d ^ a : (Localization.Away d)ˣ) : Localization.Away d) •
          (toInvert d X.M m : (invert d).obj X.M)
```

**Reads:** Def. 3.1(3): $`a \le b`$, $`(M, \varphi_M)`$ is a Frobenius module, $`M`$ is $`d`$-torsionfree, and inside $`M[1/d]`$: $`d^b \cdot M \subseteq \varphi_M(\varphi^{\ast}M)`$ (the clause `∀ m : X.M, …`: $`d^b \cdot (1 \otimes m)`$ lies in `frobImage` for every $`m`$) and $`\varphi_M(\varphi^{\ast}M) \subseteq d^a \cdot M`$ (the clause `∀ x ∈ frobImage φ d X, …`: every element of $`\varphi_M(\varphi^{\ast}M)`$ is $`d^a \cdot (1 \otimes m)`$ for some $`m`$).

**Note:** As in line 1418: exponent $`b`$ on the left, $`a`$ on the right.

**Base change of Frobenius modules** (the “tensor product” of the paper), along a ring map $`f`$ compatible with
the Frobenius maps and sending $`d`$ to $`e`$.

*Variables of the declarations below* ([`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 140–141](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L140-L141)):

```lean
variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* R} {d : R} {ψ : S →+* S} {e : S}
  (f : R →+* S) (hf : f.comp φ = ψ.comp f) (he : f d = e)
```

**`locHom`** · *plumbing* · [`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 143–146](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L143-L146)  
$`R[1/d] \to S[1/e]`$ induced by $`f`$.

<details><summary>Lean code</summary>

```lean
/-- `R[1/d] → S[1/e]` induced by `f`, when `f d = e`. -/
noncomputable def locHom : Localization.Away d →+* Localization.Away e :=
  Localization.awayLift ((toLoc e).comp f) d (by
    rw [RingHom.comp_apply, he]; exact IsLocalization.Away.algebraMap_isUnit e)
```

</details>

**`baseChangeFrobIso`** · *plumbing* · [`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 157–162](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L157-L162)  
The canonical isomorphism $`\psi^{\ast}(S \otimes_R M)[1/e] \cong S[1/e] \otimes_{R[1/d]} \varphi^{\ast}M[1/d]`$, natural in $`M`$.

<details><summary>Lean code</summary>

```lean
/-- `φ^*(S ⊗_R M)[1/e] ≅ S[1/e] ⊗_{R[1/d]} φ^*M[1/d]`, natural in `M`. -/
noncomputable def baseChangeFrobIso :
    ModuleCat.extendScalars.{u, u, u} f ⋙ frobPullbackInvert ψ e ≅
      frobPullbackInvert φ d ⋙ ModuleCat.extendScalars.{u, u, u} (locHom f he) :=
  (ModuleCat.extendScalarsComp _ _).symm ≪≫
    eqToIso (by rw [locHom_comp_frobToLoc f hf he]) ≪≫ ModuleCat.extendScalarsComp _ _
```

</details>

**`baseChangeInvertIso`** · *plumbing* · [`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 164–169](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L164-L169)  
The canonical isomorphism $`S[1/e] \otimes_{R[1/d]} M[1/d] \cong (S \otimes_R M)[1/e]`$, natural in $`M`$.

<details><summary>Lean code</summary>

```lean
/-- `S[1/e] ⊗_{R[1/d]} M[1/d] ≅ (S ⊗_R M)[1/e]`, natural in `M`. -/
noncomputable def baseChangeInvertIso :
    invert d ⋙ ModuleCat.extendScalars.{u, u, u} (locHom f he) ≅
      ModuleCat.extendScalars.{u, u, u} f ⋙ invert e :=
  (ModuleCat.extendScalarsComp _ _).symm ≪≫
    eqToIso (by rw [locHom_comp_toLoc f he]) ≪≫ ModuleCat.extendScalarsComp _ _
```

</details>

#### `WeakFrobMod.baseChange`

[`PrimitivePurity/Defs/FrobeniusModule.lean`, lines 171–188](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/FrobeniusModule.lean#L171-L188)

```lean
/-- Base change of weak Frobenius modules along `f : (R, φ, d) → (S, ψ, e)`:
`(M, φ_M) ↦ (S ⊗_R M, S[1/e] ⊗ φ_M)`. -/
noncomputable def WeakFrobMod.baseChange : WeakFrobMod φ d ⥤ WeakFrobMod ψ e where
  obj X :=
    { M := (ModuleCat.extendScalars f).obj X.M
      frob := (baseChangeFrobIso f hf he).hom.app X.M ≫
        (ModuleCat.extendScalars (locHom f he)).map X.frob ≫
        (baseChangeInvertIso f he).hom.app X.M }
  map {X Y} g :=
    { hom := (ModuleCat.extendScalars f).map g.hom
      comm := by
        have h₁ := (baseChangeFrobIso f hf he).hom.naturality g.hom
        have h₂ := (baseChangeInvertIso f he).hom.naturality g.hom
        simp only [Functor.comp_map] at h₁ h₂
        rw [reassoc_of% h₁, ← Functor.map_comp_assoc, g.comm, Functor.map_comp_assoc, h₂]
        simp only [Category.assoc] }
  map_id X := by ext1; simp
  map_comp f g := by ext1; simp
```

**Reads:** base change of weak Frobenius modules, $`(M, \varphi_M) \mapsto (S \otimes_R M,\ S[1/e] \otimes \varphi_M)`$ (the latter composed with the two canonical isomorphisms), on objects (`obj`) and morphisms (`map`). This is the tensor product of Frobenius modules in Def. 3.22 and in the theorems.

### 2D. Reflexive modules (Def. 3.3(2))

> **Definition 3.3**. Let $`(A,I)`$ be a transversal prism, let $`n\in \mathbb{N}`$.
>
> (1) A finitely generated module $`M`$ over $`A`$ is called
>
> - *analytically locally free* if the restriction of $`M`$ onto $`\mathrm{Spec}(A)\backslash V(p,I)`$ is locally free;
>
> - *saturated* if it is $`p`$-torsionfree, $`I`$-torsionfree, and satisfies the equality $`M=M[1/p]\cap M[1/I]`$;
>
> - *reflexive* if it is analytically locally free, and the Koszul complex $`\mathrm{Kos}_M(p,d)`$ is discrete, where $`d`$ is any generator of $`I`$ up to passing to a Zariski cover.
>
> (2) A finitely generated module $`M`$ over $`A/p^nA`$ is called *reflexive* if $`M`$ is $`I`$-torsionfree, the localization $`M[1/I]`$ is finite projective over $`A/p^nA[1/I]`$, and the reduction $`M/IM`$ is generically locally free over $`A/(p^n,I)A`$.
>
> For $`A'\in \lbrace A, A/p^nA\rbrace`$ and $`*\in \lbrace \mathrm{refl},\mathrm{sat}\rbrace`$, we use $`\mathrm{Coh}^{w\varphi}_*(A')`$ to denote the full subcategory of reflexive/saturated weak Frobenius modules over $`A'`$, and similarly use $`\mathrm{Coh}^{w\varphi}_*(A')`$ and $`\mathrm{Coh}^{\varphi,[a,b]}_*(A')`$ for the full subcategories of weak Frobenius modules or Frobenius modules with prescribed heights.
>
> — *Definition 3.3*, `Ogus.tex` lines 1428–1441

*Variables of the declarations below; the theorems use $`B = A/p^nA`$* ([`PrimitivePurity/Defs/Reflexive.lean`, line 37](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Reflexive.lean#L37-L37)):

```lean
variable {B : Type u} [CommRing B] (d : B)
```

#### `IsReflexive`

[`PrimitivePurity/Defs/Reflexive.lean`, lines 43–57](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Reflexive.lean#L43-L57) · Paper: line 1438

```lean
/-- Definition 3.3(2), with `I = (d)`: `M` is finitely generated, `d`-torsionfree, `M[1/d]` is
finite projective over `B[1/d]`, and for every prime `Q` minimal over `d`, `M_Q/dM_Q` is free
over `B_Q/dB_Q` (generic-stalk reading, V7). -/
def IsReflexive : ObjectProperty (ModuleCat.{u} B) := fun M =>
  Module.Finite B M ∧ IsSMulRegular M d ∧
    Module.Finite (Localization.Away d) (LocalizedModule (Submonoid.powers d) M) ∧
    Module.Projective (Localization.Away d) (LocalizedModule (Submonoid.powers d) M) ∧
    ∀ Q : (Ideal.span {d}).minimalPrimes,
      Module.Free
        (Localization.AtPrime (Q : Ideal B) ⧸
          Ideal.span {algebraMap B (Localization.AtPrime (Q : Ideal B)) d})
        (LocalizedModule (Q : Ideal B).primeCompl M ⧸
          (Ideal.span {algebraMap B (Localization.AtPrime (Q : Ideal B)) d}) •
            (⊤ : Submodule (Localization.AtPrime (Q : Ideal B))
              (LocalizedModule (Q : Ideal B).primeCompl M)))
```

**Reads:** $`M`$ is finitely generated, $`d`$-torsionfree, $`M[1/d]`$ is finite projective over $`B[1/d]`$, and for every prime $`Q`$ minimal over $`(d)`$, $`M_Q/dM_Q`$ is free over $`B_Q/dB_Q`$.

**Note:** Def. 3.3(2) with $`I = (d)`$. “The reduction $`M/IM`$ is generically locally free over $`A/(p^n,I)A`$” is read at the generic points of $`\mathrm{Spec}(B/dB)`$, i.e. the primes minimal over $`d`$ (V7); for the noetherian rings of the theorem this is the same as $`M/dM`$ being locally free on a dense open subset.

#### `CohRefl`

[`PrimitivePurity/Defs/Reflexive.lean`, lines 59–60](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Reflexive.lean#L59-L60)

```lean
/-- `Coh_refl(B)`. -/
abbrev CohRefl := (IsReflexive d).FullSubcategory
```

**Reads:** $`\mathrm{Coh}_{\mathrm{refl}}(B)`$: the full subcategory of reflexive modules.

*From here on also* ([`PrimitivePurity/Defs/Reflexive.lean`, line 62](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Reflexive.lean#L62-L62)):

```lean
variable (φ : B →+* B)
```

#### `IsReflexiveFrob`

[`PrimitivePurity/Defs/Reflexive.lean`, lines 64–66](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Reflexive.lean#L64-L66) · Paper: lines 1440, 1921

```lean
/-- `Coh^φ_refl(B)`: Frobenius modules (Def. 3.1(2)) whose underlying module is reflexive. -/
def IsReflexiveFrob : ObjectProperty (WeakFrobMod φ d) := fun X =>
  IsReflexive d X.M ∧ IsFrobenius φ d X
```

**Reads:** a weak Frobenius module over $`B`$ whose module is reflexive and which is a Frobenius module.

**Note:** The notation of line 1440 repeats $`\mathrm{Coh}^{w\varphi}`$ (erratum E12); Theorem 3.23 (line 1921) is about Frobenius modules.

#### `CohReflFrob`

[`PrimitivePurity/Defs/Reflexive.lean`, lines 68–69](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Reflexive.lean#L68-L69)

```lean
/-- `Coh^φ_refl(B)`. -/
abbrev CohReflFrob := (IsReflexiveFrob d φ).FullSubcategory
```

**Reads:** $`\mathrm{Coh}^\varphi_{\mathrm{refl}}(B)`$: the full subcategory of those, with the morphisms of weak Frobenius modules.

### 2E. Tuples: the categories $`\mathcal{G}_{(A,I),n}`$ and $`\mathcal{G}^\varphi_{(A,I),n}`$ (Def. 3.22)

> **Definition 3.22**. Let $`(A,I)`$ be a transversal regular prism, and let $`n\in \mathbb{N}\cup\lbrace \infty\rbrace`$. We define the category $`\mathcal{G}^{(\varphi)}_{(A,I),n}`$ consisting of the tuples as below
>
> ```math
> \bigl( M_{\text{ét}}; (M_{\mathfrak{p}}, \alpha_{\mathfrak{p}})_{\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})} \bigr),
> ```
>
> where
>
> - $`M_{\text{ét}}`$ is a finite projective (Frobenius) module over $`A\langle 1/I \rangle/p^nA\langle 1/I \rangle`$;
>
> - $`M_{\mathfrak{p}}`$ is a finite projective (Frobenius) module over $`A_{L_{\mathfrak{p}}}/p^nA_{L_{\mathfrak{p}}}`$, for each $`\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})`$;
>
> - $`\alpha_\mathfrak{p}:M_{\text{ét}} \otimes_{A\langle 1/I \rangle} A_{L_{\mathfrak{p}}}\langle 1/I \rangle \xrightarrow{\sim} M_{L_{\mathfrak{p}}} \otimes_{A_{L_{\mathfrak{p}}}} A_{L_{\mathfrak{p}}}\langle 1/I \rangle`$ is an isomorphism of (Frobenius) modules over $`A_{L_{\mathfrak{p}}}\langle 1/I \rangle/p^nA_{L_{\mathfrak{p}}}\langle 1/I \rangle`$, for each $`\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})`$.
>
> The morphisms are defined as maps of tuples that are compatible with the linear structures (and the Frobenius structures). A tuple $`\bigl( M_{\text{ét}}; (M_{\mathfrak{p}}, \alpha_{\mathfrak{p}})_{\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})} \bigr)`$ in $`\mathcal{G}^{\varphi}_{(A,I),n}`$ has *Frobenius height in $`[a,b]`$* if each $`M_\mathfrak{p}`$ has Frobenius height in $`[a,b]`$ for all $`\mathfrak{p}\in \mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})`$. When $`n=\infty`$, we use $`\mathcal{G}^{(\varphi)}_{(A,I)}`$ to abbreviate the notation $`\mathcal{G}^{(\varphi)}_{(A,I), \infty}`$.
>
> — *Definition 3.22*, `Ogus.tex` lines 1897–1912

*Variables of the declarations below* ([`PrimitivePurity/Defs/Tuples.lean`, lines 40–41](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L40-L41)):

```lean
variable {B : Type u} [CommRing B] (d : B)
variable {ι : Type u} (T : ι → Type u) [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)]
```

A ring $`B`$, an element $`d`$, and a family of $`B`$-algebras $`T_i`$ ($`i`$ in an index type `ι`). The theorems use $`B = A/p^nA`$, $`\iota =`$ `P.Ass` and
$`T_\mathfrak{p} = A_{L_\mathfrak{p}}/p^n`$, so that $`B[1/d]`$ and $`T_i[1/d]`$ play $`A\langle 1/I\rangle/p^n`$ and
$`A_{L_\mathfrak{p}}\langle 1/I\rangle/p^n`$ (V3). This file treats finite $`n`$; $`n = \infty`$ is §2G.

**`TInvD`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 45–46](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L45-L46)  
$`T_i[1/d]`$.

<details><summary>Lean code</summary>

```lean
/-- `T i [1/d]`. -/
abbrev TInvD (i : ι) : Type u := Localization.Away (algebraMap B (T i) d)
```

</details>

**`etMap`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 48–50](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L48-L50)  
$`B[1/d] \to T_i[1/d]`$.

<details><summary>Lean code</summary>

```lean
/-- `B[1/d] → T i [1/d]`. -/
noncomputable abbrev etMap (i : ι) : Localization.Away d →+* TInvD d T i :=
  Localization.awayMap (algebraMap B (T i)) d
```

</details>

**`locMap`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 52–54](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L52-L54)  
$`T_i \to T_i[1/d]`$.

<details><summary>Lean code</summary>

```lean
/-- `T i → T i [1/d]`. -/
noncomputable abbrev locMap (i : ι) : T i →+* TInvD d T i :=
  algebraMap (T i) (TInvD d T i)
```

</details>

#### `WeakTuple`

[`PrimitivePurity/Defs/Tuples.lean`, lines 69–78](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L69-L78) · Paper: lines 1901–1907

```lean
/-- A tuple `(M_et; (M_i, α_i))` with no finiteness conditions. -/
structure WeakTuple where
  /-- `M_et`, a module over `B[1/d]`. -/
  et : ModuleCat.{u} (Localization.Away d)
  /-- `M_i`, a module over `T i`. -/
  loc : (i : ι) → ModuleCat.{u} (T i)
  /-- `α_i : M_et ⊗ T i[1/d] ≅ M_i ⊗ T i[1/d]`. -/
  glue : (i : ι) →
    (ModuleCat.extendScalars (etMap d T i)).obj et ≅
      (ModuleCat.extendScalars (locMap d T i)).obj (loc i)
```

**Reads:** a tuple $`(M_{ét}; (M_i, \alpha_i)_i)`$: a $`B[1/d]`$-module $`M_{ét}`$, a $`T_i`$-module $`M_i`$ for every $`i`$, and isomorphisms of $`T_i[1/d]`$-modules $`\alpha_i : M_{ét} \otimes_{B[1/d]} T_i[1/d] \cong M_i \otimes_{T_i} T_i[1/d]`$. No finiteness conditions.

**Note:** Erratum E4: the paper's $`M_{L_\mathfrak{p}}`$ in the target of $`\alpha_\mathfrak{p}`$ (line 1907) is read $`M_\mathfrak{p}`$.

#### `WeakTuple.Hom`

[`PrimitivePurity/Defs/Tuples.lean`, lines 84–90](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L84-L90) · Paper: line 1909

```lean
/-- Morphisms of tuples: compatible linear maps. -/
@[ext]
structure Hom (X Y : WeakTuple d T) where
  et : X.et ⟶ Y.et
  loc : (i : ι) → X.loc i ⟶ Y.loc i
  comm : ∀ i, (ModuleCat.extendScalars (etMap d T i)).map et ≫ (Y.glue i).hom =
    (X.glue i).hom ≫ (ModuleCat.extendScalars (locMap d T i)).map (loc i)
```

**Reads:** morphisms: a $`B[1/d]`$-linear map $`M_{ét} \to N_{ét}`$ and $`T_i`$-linear maps $`M_i \to N_i`$, compatible with the $`\alpha_i`$.

#### `IsTuple`

[`PrimitivePurity/Defs/Tuples.lean`, lines 113–117](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L113-L117) · Paper: lines 1905–1906

```lean
/-- Definition 3.22: `M_et` finite projective over `B[1/d]`, each `M_i` finite projective over
`T i`. -/
def IsTuple : ObjectProperty (WeakTuple d T) := fun X =>
  (Module.Finite (Localization.Away d) X.et ∧ Module.Projective (Localization.Away d) X.et) ∧
    ∀ i, Module.Finite (T i) (X.loc i) ∧ Module.Projective (T i) (X.loc i)
```

**Reads:** $`M_{ét}`$ is finite projective over $`B[1/d]`$ and every $`M_i`$ is finite projective over $`T_i`$.

#### `Tuple`

[`PrimitivePurity/Defs/Tuples.lean`, lines 119–120](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L119-L120)

```lean
/-- The category `𝒢_{(A,I),n}`. -/
abbrev Tuple := (IsTuple d T).FullSubcategory
```

**Reads:** $`\mathcal{G}_{(A,I),n}`$: the full subcategory of such tuples.

**`baseChangeGlue`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 122–129](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L122-L129)  
The canonical isomorphism $`(M \otimes B[1/d]) \otimes T_i[1/d] \cong (M \otimes T_i) \otimes T_i[1/d]`$, natural in $`M`$.

<details><summary>Lean code</summary>

```lean
/-- The canonical isomorphism `(M ⊗ B[1/d]) ⊗ T i[1/d] ≅ (M ⊗ T i) ⊗ T i[1/d]`, natural in `M`. -/
noncomputable def baseChangeGlue (i : ι) :
    ModuleCat.extendScalars.{u, u, u} (algebraMap B (Localization.Away d)) ⋙
        ModuleCat.extendScalars.{u, u, u} (etMap d T i) ≅
      ModuleCat.extendScalars.{u, u, u} (algebraMap B (T i)) ⋙
        ModuleCat.extendScalars.{u, u, u} (locMap d T i) :=
  (ModuleCat.extendScalarsComp _ _).symm ≪≫
    eqToIso (by rw [etMap_comp_algebraMap]) ≪≫ ModuleCat.extendScalarsComp _ _
```

</details>

#### `baseChange`

[`PrimitivePurity/Defs/Tuples.lean`, lines 131–142](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L131-L142) · Paper: line 1923

```lean
/-- The tensor product functor `M ↦ (M ⊗ B[1/d]; M ⊗ T i, canonical α)`. -/
noncomputable def baseChange : ModuleCat.{u} B ⥤ WeakTuple d T where
  obj M :=
    { et := (ModuleCat.extendScalars (algebraMap B (Localization.Away d))).obj M
      loc := fun i => (ModuleCat.extendScalars (algebraMap B (T i))).obj M
      glue := fun i => (baseChangeGlue d T i).app M }
  map φ :=
    { et := (ModuleCat.extendScalars (algebraMap B (Localization.Away d))).map φ
      loc := fun i => (ModuleCat.extendScalars (algebraMap B (T i))).map φ
      comm := fun i => (baseChangeGlue d T i).hom.naturality φ }
  map_id M := by ext <;> simp
  map_comp f g := by ext <;> simp
```

**Reads:** the tensor product functor $`M \mapsto (M \otimes_B B[1/d];\ M \otimes_B T_i,\ \text{canonical } \alpha_i)`$.

#### `intersectionSet`

[`PrimitivePurity/Defs/Tuples.lean`, lines 144–152](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L144-L152) · Paper: lines 1927–1928

```lean
/-- The set `M_et ∩ ∏ M_i` of the proof of Theorem 3.23 (lines 1927–1928): the `m ∈ M_et` such
that for every `i`, `α_i(m ⊗ 1)` lies in the image of `M_i → M_i ⊗ T i[1/d]`. This is the inverse
image of `∏ M_i` in `M_et`; it is an intersection of submodules of a common module when the maps
`M_et → ∏ M_i[1/d]` and `M_i → M_i[1/d]` are injective, as they are for the tuples of
Theorem 3.23 (line 1928), but not for arbitrary weak tuples. -/
def intersectionSet (X : WeakTuple d T) : Set X.et :=
  {m | ∀ i, ∃ x : X.loc i,
    (X.glue i).hom.hom ((ModuleCat.extendRestrictScalarsAdj (etMap d T i)).unit.app X.et m) =
      (ModuleCat.extendRestrictScalarsAdj (locMap d T i)).unit.app (X.loc i) x}
```

**Reads:** $`M_{ét} \cap \prod M_i`$: the $`m \in M_{ét}`$ such that for every $`i`$, $`\alpha_i(m \otimes 1)`$ lies in the image of $`M_i \to M_i \otimes T_i[1/d]`$.

**Note:** Written as an inverse image, so that it needs no embedding (cf. erratum E16). For the tuples of Theorem 3.23 all maps involved are injective and it is the intersection of line 1928.

#### `FrobData`

[`PrimitivePurity/Defs/Tuples.lean`, lines 156–170](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L156-L170)

```lean
/-- Frobenius endomorphisms of `B`, `T i`, `B[1/d]`, `T i[1/d]`, compatible with all the
structure maps. (For a prism they are induced by `φ_A`; see `Defs/Prism.lean`.) -/
structure FrobData where
  /-- Frobenius on `B`. -/
  φB : B →+* B
  /-- Frobenius on `T i`. -/
  φT : ∀ i, T i →+* T i
  /-- Frobenius on `B[1/d]`. -/
  φet : Localization.Away d →+* Localization.Away d
  /-- Frobenius on `T i[1/d]`. -/
  φTet : ∀ i, TInvD d T i →+* TInvD d T i
  toLoc_comp : (toLoc d).comp φB = φet.comp (toLoc d)
  algebraMap_comp : ∀ i, (algebraMap B (T i)).comp φB = (φT i).comp (algebraMap B (T i))
  etMap_comp : ∀ i, (etMap d T i).comp φet = (φTet i).comp (etMap d T i)
  locMap_comp : ∀ i, (locMap d T i).comp (φT i) = (φTet i).comp (locMap d T i)
```

**Reads:** Frobenius endomorphisms of $`B`$, of each $`T_i`$, of $`B[1/d]`$ and of each $`T_i[1/d]`$, commuting with all the structure maps. In the theorems this is `P.frobData n` (§2A), built from $`\varphi_A`$.

*From here on, Frobenius data `F` are fixed* ([`PrimitivePurity/Defs/Tuples.lean`, line 172](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L172-L172)):

```lean
variable {d T} (F : FrobData d T)
```

**`etBaseChange`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 174–178](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L174-L178)  
Base change of weak Frobenius modules $`M_{ét} \mapsto M_{ét} \otimes T_i[1/d]`$.

<details><summary>Lean code</summary>

```lean
/-- Base change `M_et ↦ M_et ⊗ T i[1/d]` of weak Frobenius modules. -/
noncomputable abbrev etBaseChange (i : ι) :
    WeakFrobMod F.φet (toLoc d d) ⥤
      WeakFrobMod (F.φTet i) (locMap d T i (algebraMap B (T i) d)) :=
  WeakFrobMod.baseChange (etMap d T i) (F.etMap_comp i) (etMap_d d T i)
```

</details>

**`locBaseChange`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 180–184](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L180-L184)  
Base change of weak Frobenius modules $`M_i \mapsto M_i \otimes T_i[1/d]`$ (`rfl`: $`d`$ goes to $`d`$ by definition).

<details><summary>Lean code</summary>

```lean
/-- Base change `M_i ↦ M_i ⊗ T i[1/d]` of weak Frobenius modules. -/
noncomputable abbrev locBaseChange (i : ι) :
    WeakFrobMod (F.φT i) (algebraMap B (T i) d) ⥤
      WeakFrobMod (F.φTet i) (locMap d T i (algebraMap B (T i) d)) :=
  WeakFrobMod.baseChange (locMap d T i) (F.locMap_comp i) rfl
```

</details>

**`etBaseChangeObj`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 190–193](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L190-L193)  
`etBaseChange` on objects, as a named definition (this only helps Lean's type checker).

<details><summary>Lean code</summary>

```lean
/-- `M ↦ M ⊗ T i[1/d]` on weak Frobenius modules over `B[1/d]`. -/
noncomputable def etBaseChangeObj (i : ι) (X : WeakFrobMod F.φet (toLoc d d)) :
    WeakFrobMod (F.φTet i) (locMap d T i (algebraMap B (T i) d)) :=
  (etBaseChange F i).obj X
```

</details>

**`etBaseChangeMap`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 195–198](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L195-L198)  
`etBaseChange` on morphisms.

<details><summary>Lean code</summary>

```lean
/-- `f ↦ f ⊗ T i[1/d]`. -/
noncomputable def etBaseChangeMap (i : ι) {X Y : WeakFrobMod F.φet (toLoc d d)} (f : X ⟶ Y) :
    etBaseChangeObj F i X ⟶ etBaseChangeObj F i Y :=
  (etBaseChange F i).map f
```

</details>

**`locBaseChangeObj`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 200–203](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L200-L203)  
`locBaseChange` on objects.

<details><summary>Lean code</summary>

```lean
/-- `M ↦ M ⊗ T i[1/d]` on weak Frobenius modules over `T i`. -/
noncomputable def locBaseChangeObj (i : ι) (X : WeakFrobMod (F.φT i) (algebraMap B (T i) d)) :
    WeakFrobMod (F.φTet i) (locMap d T i (algebraMap B (T i) d)) :=
  (locBaseChange F i).obj X
```

</details>

**`locBaseChangeMap`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 205–208](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L205-L208)  
`locBaseChange` on morphisms.

<details><summary>Lean code</summary>

```lean
/-- `f ↦ f ⊗ T i[1/d]`. -/
noncomputable def locBaseChangeMap (i : ι) {X Y : WeakFrobMod (F.φT i) (algebraMap B (T i) d)}
    (f : X ⟶ Y) : locBaseChangeObj F i X ⟶ locBaseChangeObj F i Y :=
  (locBaseChange F i).map f
```

</details>

#### `WeakFrobTuple`

[`PrimitivePurity/Defs/Tuples.lean`, lines 225–234](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L225-L234) · Paper: lines 1901–1907

```lean
/-- A tuple of weak Frobenius modules whose gluing maps are isomorphisms of weak Frobenius
modules over `T i[1/d]`. No finiteness conditions. -/
structure WeakFrobTuple where
  /-- `M_et` with its Frobenius structure. -/
  et : WeakFrobMod F.φet (toLoc d d)
  /-- `M_i` with its Frobenius structure. -/
  loc : (i : ι) → WeakFrobMod (F.φT i) (algebraMap B (T i) d)
  /-- `α_i : M_et ⊗ T i[1/d] ≅ M_i ⊗ T i[1/d]`, an isomorphism of weak Frobenius modules over
  `T i[1/d]` (both sides with the base-changed Frobenius structures). -/
  glue : (i : ι) → etBaseChangeObj F i et ≅ locBaseChangeObj F i (loc i)
```

**Reads:** a tuple of weak Frobenius modules: $`M_{ét}`$ over $`B[1/d]`$, $`M_i`$ over $`T_i`$, and isomorphisms $`\alpha_i : M_{ét} \otimes T_i[1/d] \cong M_i \otimes T_i[1/d]`$ of weak Frobenius modules over $`T_i[1/d]`$ (both sides with the base-changed Frobenius structures, so $`\alpha_i`$ commutes with them). No finiteness conditions.

#### `WeakFrobTuple.Hom`

[`PrimitivePurity/Defs/Tuples.lean`, lines 240–248](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L240-L248) · Paper: line 1909

```lean
/-- Morphisms: maps of the pieces compatible with the Frobenius structures (morphisms of weak
Frobenius modules) and with `α` (a commutative square of weak Frobenius modules over
`T i[1/d]`). -/
@[ext]
structure Hom (X Y : WeakFrobTuple F) where
  et : X.et ⟶ Y.et
  loc : (i : ι) → X.loc i ⟶ Y.loc i
  comm : ∀ i, etBaseChangeMap F i et ≫ (Y.glue i).hom =
    (X.glue i).hom ≫ locBaseChangeMap F i (loc i)
```

**Reads:** morphisms: morphisms of weak Frobenius modules on each piece whose base changes commute with the $`\alpha_i`$.

**`WeakFrobTuple.lift`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 271–285](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L271-L285)  
Assembles functors into each piece, with natural gluing isomorphisms, into a functor into tuples (used to define `baseChangeFrob`).

<details><summary>Lean code</summary>

```lean
/-- Assemble functors into `M_et` and each `M_i`, with natural gluing isomorphisms, into a functor
to tuples. The functor laws are proved here once, for abstract component functors: proving them
directly for concrete base-change functors made Lean unfold `ModuleCat.extendScalars` (>12 GB). -/
noncomputable def lift {C : Type*} [Category C] (Get : C ⥤ WeakFrobMod F.φet (toLoc d d))
    (Gloc : (i : ι) → C ⥤ WeakFrobMod (F.φT i) (algebraMap B (T i) d))
    (glue : (X : C) → (i : ι) → etBaseChangeObj F i (Get.obj X) ≅
      locBaseChangeObj F i ((Gloc i).obj X))
    (nat : ∀ {X Y : C} (g : X ⟶ Y) (i : ι),
      etBaseChangeMap F i (Get.map g) ≫ (glue Y i).hom =
        (glue X i).hom ≫ locBaseChangeMap F i ((Gloc i).map g)) :
    C ⥤ WeakFrobTuple F where
  obj X := ⟨Get.obj X, fun i => (Gloc i).obj X, glue X⟩
  map g := ⟨Get.map g, fun i => (Gloc i).map g, nat g⟩
  map_id X := hom_ext (Get.map_id X) (fun i => (Gloc i).map_id X)
  map_comp f g := hom_ext (Get.map_comp f g) (fun i => (Gloc i).map_comp f g)
```

</details>

**`WeakFrobTuple.toWeakTuple`** · *plumbing* · [`PrimitivePurity/Defs/Tuples.lean`, lines 287–296](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L287-L296)  
The underlying tuple of modules (forget the Frobenius structures).

<details><summary>Lean code</summary>

```lean
/-- The underlying linear tuple: the underlying modules and the underlying linear
isomorphisms `α_i`. -/
def toWeakTuple (X : WeakFrobTuple F) : WeakTuple d T where
  et := X.et.M
  loc i := (X.loc i).M
  glue i :=
    { hom := (X.glue i).hom.hom
      inv := (X.glue i).inv.hom
      hom_inv_id := congrArg WeakFrobMod.Hom.hom (X.glue i).hom_inv_id
      inv_hom_id := congrArg WeakFrobMod.Hom.hom (X.glue i).inv_hom_id }
```

</details>

#### `IsFrobTuple`

[`PrimitivePurity/Defs/Tuples.lean`, lines 300–305](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L300-L305) · Paper: lines 1905–1907

```lean
/-- Definition 3.22 (Frobenius version): a weak Frobenius tuple (whose `α_i` are already
isomorphisms of weak Frobenius modules) in which `M_et` and every `M_i` are finite projective
Frobenius modules. -/
def IsFrobTuple : ObjectProperty (WeakFrobTuple F) := fun X =>
  IsTuple d T X.toWeakTuple ∧ IsFrobenius F.φet (toLoc d d) X.et ∧
    ∀ i, IsFrobenius (F.φT i) (algebraMap B (T i) d) (X.loc i)
```

**Reads:** the underlying tuple lies in $`\mathcal{G}`$ (finite projective pieces), and $`M_{ét}`$ and every $`M_i`$ are Frobenius modules ($`\varphi_M`$ an isomorphism). The compatibility of $`\alpha_i`$ with Frobenius is part of every weak Frobenius tuple.

#### `FrobTuple`

[`PrimitivePurity/Defs/Tuples.lean`, lines 307–308](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L307-L308)

```lean
/-- The category `𝒢^φ_{(A,I),n}`. -/
abbrev FrobTuple := (IsFrobTuple F).FullSubcategory
```

**Reads:** $`\mathcal{G}^\varphi_{(A,I),n}`$.

#### `FrobTuple.HasHeight`

[`PrimitivePurity/Defs/Tuples.lean`, lines 310–314](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/Tuples.lean#L310-L314) · Paper: line 1910

```lean
/-- Definition 3.22, last sentence: for integers `a ≤ b`, an object of `𝒢^φ` has Frobenius height
in `[a, b]` if every `M_i` does (Definition 3.1(3)). The order `a ≤ b` is required even when there
are no indices `i`. -/
def FrobTuple.HasHeight {F : FrobData d T} (X : FrobTuple F) (a b : ℤ) : Prop :=
  a ≤ b ∧ ∀ i, PrimitivePurity.HasHeight (F.φT i) (algebraMap B (T i) d) (X.obj.loc i) a b
```

**Reads:** $`a \le b`$, and every $`M_i`$ has Frobenius height in $`[a, b]`$.

**Note:** As in line 1910 the condition is on the $`M_\mathfrak{p}`$ only (for $`M_{ét}`$ it would be automatic, $`d`$ being a unit; cf. the footnote at line 1415). $`a \le b`$ is stated separately because the condition on the $`M_\mathfrak{p}`$ is vacuous when there are no indices (only for $`A = 0`$).

The tensor product functor on Frobenius modules is in `BaseChangeFrob.lean`.

*Variables of the declarations below* ([`PrimitivePurity/Defs/BaseChangeFrob.lean`, line 27](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/BaseChangeFrob.lean#L27-L27)):

```lean
variable {R : Type u} [CommRing R] {φ : R →+* R} {e : R}
```

**`WeakFrobMod.isoOfHom`** · *plumbing* · [`PrimitivePurity/Defs/BaseChangeFrob.lean`, lines 29–40](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/BaseChangeFrob.lean#L29-L40)  
A linear isomorphism whose forward map commutes with the Frobenius structures, as an isomorphism of weak Frobenius modules.

<details><summary>Lean code</summary>

```lean
/-- A linear isomorphism of the underlying modules whose forward map commutes with the Frobenius
structures is an isomorphism of weak Frobenius modules (the inverse then commutes as well). -/
noncomputable def WeakFrobMod.isoOfHom {X Y : WeakFrobMod φ e} (α : X.M ≅ Y.M)
    (comm : (frobPullbackInvert φ e).map α.hom ≫ Y.frob = X.frob ≫ (invert e).map α.hom) :
    X ≅ Y where
  hom := ⟨α.hom, comm⟩
  inv := ⟨α.inv, by
    change ((frobPullbackInvert φ e).mapIso α).inv ≫ X.frob = Y.frob ≫ ((invert e).mapIso α).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact comm.symm⟩
  hom_inv_id := WeakFrobMod.hom_ext α.hom_inv_id
  inv_hom_id := WeakFrobMod.hom_ext α.inv_hom_id
```

</details>

*Variables of the declarations below* ([`PrimitivePurity/Defs/BaseChangeFrob.lean`, lines 180–181](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/BaseChangeFrob.lean#L180-L181)):

```lean
variable {B : Type u} [CommRing B] {d : B}
variable {ι : Type u} {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)]
```

*and* ([`PrimitivePurity/Defs/BaseChangeFrob.lean`, line 220](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/BaseChangeFrob.lean#L220-L220)):

```lean
variable (F : FrobData d T)
```

#### `baseChangeGlue_comm` (theorem)

[`PrimitivePurity/Defs/BaseChangeFrob.lean`, lines 222–230](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/BaseChangeFrob.lean#L222-L230)

```lean
/-- The canonical isomorphism `(M ⊗ B[1/d]) ⊗ T i[1/d] ≅ (M ⊗ T i) ⊗ T i[1/d]` commutes with the
base-changed Frobenius structures of both sides. -/
theorem baseChangeGlue_comm (N : WeakFrobMod F.φB d) (i : ι) :
    (frobPullbackInvert (F.φTet i) (locMap d T i (algebraMap B (T i) d))).map
        ((baseChangeGlue d T i).hom.app N.M) ≫
      (locBaseChangeObj F i
        ((WeakFrobMod.baseChange (algebraMap B (T i)) (F.algebraMap_comp i) rfl).obj N)).frob =
    (etBaseChangeObj F i ((WeakFrobMod.baseChange (toLoc d) F.toLoc_comp rfl).obj N)).frob ≫
      (invert (locMap d T i (algebraMap B (T i) d))).map ((baseChangeGlue d T i).hom.app N.M) :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** the canonical isomorphism $`(M \otimes B[1/d]) \otimes T_i[1/d] \cong (M \otimes T_i) \otimes T_i[1/d]`$ commutes with the base-changed Frobenius structures of both sides (proved in the file).

#### `baseChangeFrob`

[`PrimitivePurity/Defs/BaseChangeFrob.lean`, lines 252–260](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Defs/BaseChangeFrob.lean#L252-L260) · Paper: line 1923

```lean
/-- The tensor product functor on weak Frobenius modules over `B`:
`(M, φ_M) ↦ (M ⊗ B[1/d]; M ⊗ T i, canonical α)`, with the base-changed Frobenius structures;
each `α_i` is the canonical isomorphism `baseChangeGlue`, as an isomorphism of weak Frobenius
modules by `baseChangeGlue_comm`. -/
noncomputable def baseChangeFrob : WeakFrobMod F.φB d ⥤ WeakFrobTuple F :=
  WeakFrobTuple.lift (WeakFrobMod.baseChange (toLoc d) F.toLoc_comp rfl)
    (fun i => WeakFrobMod.baseChange (algebraMap B (T i)) (F.algebraMap_comp i) rfl)
    (fun M i => WeakFrobMod.isoOfHom ((baseChangeGlue d T i).app M.M) (baseChangeGlue_comm F M i))
    (fun g i => WeakFrobMod.hom_ext ((baseChangeGlue d T i).hom.naturality g.hom))
```

**Reads:** the tensor product functor on weak Frobenius modules: $`(M, \varphi_M) \mapsto (M \otimes B[1/d];\ M \otimes T_i,\ \text{canonical } \alpha_i)`$ with the base-changed Frobenius structures; $`\alpha_i`$ is `baseChangeGlue`, an isomorphism of weak Frobenius modules by `baseChangeGlue_comm`.

### 2F. The completed rings at the infinite level (Def. 3.22 for $`n = \infty`$)

> We also remind the reader of a convention that for a (derived) $`p`$-complete ring $`A`$, the quotient ring $`A/p^nA`$ is defined to be the ring $`A`$ itself when $`n=\infty`$.
>
> — *Convention before Definition 3.22*, `Ogus.tex` line 1896

At $`n = \infty`$ the rings of Definition 3.22 (quoted in §2E) are $`A`$, $`A_{L_\mathfrak{p}}`$, $`A\langle 1/I\rangle = A[1/I]^\wedge_p`$ and $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$. The first entries are general helpers about
completions.

*Variables of the declarations below* ([`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 18–23](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L18-L23)):

```lean
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable (I : Ideal R) (J : Ideal S)

variable (f : ∀ n : ℕ, R ⧸ I ^ n →+* S ⧸ J ^ n)
    (hf : ∀ {m n} (h : m ≤ n), (Ideal.Quotient.factorPow J h).comp (f n) =
      (f m).comp (Ideal.Quotient.factorPow I h))
```

**`liftLevels`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 32–34](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L32-L34)  
Assembles compatible maps $`R/I^n \to S/J^n`$ into a map of completions $`R^\wedge_I \to S^\wedge_J`$.

<details><summary>Lean code</summary>

```lean
private def liftLevels : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J (fun n => (f n).comp (AdicCompletion.evalₐ I n).toRingHom)
    (fun h => levels_compatible I J f hf h)
```

</details>

*and, for `adicMap`* ([`PrimitivePurity/Infinite/Defs/Completion.lean`, line 40](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L40-L40)):

```lean
variable (g : R →+* S) (h : I ≤ J.comap g)
```

**`adicMap`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 53–56](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L53-L56)  
A ring map $`g : R \to S`$ with $`I \subseteq g^{-1}(J)`$ induces $`R^\wedge_I \to S^\wedge_J`$, level by level $`R/I^n \to S/J^n`$.

<details><summary>Lean code</summary>

```lean
/-- A ring homomorphism preserving the ideals induces a homomorphism on completions. -/
def adicMap : AdicCompletion I R →+* AdicCompletion J S :=
  liftLevels I J (fun n => Ideal.quotientMap _ g (pow_le_comap_pow I J g h n))
    (fun hmn => quotientMap_compatible I J g h hmn)
```

</details>

*Variables of the declarations below* ([`PrimitivePurity/Infinite/Defs/Completion.lean`, line 77](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L77-L77)):

```lean
variable {R : Type u} [CommRing R] (p : ℕ) (d : R)
```

**`padicIdeal, awayIdeal, Level, residue`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 79–83](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L79-L83)  
The ideal $`(p)`$ of a ring · the ideal $`(p)`$ of $`R[1/d]`$ · the ring $`R[1/d]/p^n`$ · the map $`R \to R[1/d]/p^n`$.

<details><summary>Lean code</summary>

```lean
private abbrev padicIdeal (B : Type u) [CommRing B] := Ideal.span {(p : B)}
private abbrev awayIdeal := padicIdeal p (Localization.Away d)
private abbrev Level (n : ℕ) := Localization.Away d ⧸ (awayIdeal p d) ^ n
private abbrev residue (n : ℕ) : R →+* Level p d n :=
  (Ideal.Quotient.mk _).comp (toLoc d)
```

</details>

*and, for the Frobenius* ([`PrimitivePurity/Infinite/Defs/Completion.lean`, line 96](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L96-L96)):

```lean
variable (φ : R →+* R) (hu : ∀ n, IsUnit (residue p d n (φ d)))
```

**`frobLevel`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 98–108](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L98-L108)  
The Frobenius of $`R[1/d]/p^n`$, $`a/d^k \mapsto \varphi(a)/\varphi(d)^k`$, given (hypothesis `hu`) that $`\varphi(d)`$ is a unit there.

<details><summary>Lean code</summary>

```lean
private def frobLevel (n : ℕ) : Level p d n →+* Level p d n :=
  Ideal.Quotient.lift _ (Localization.awayLift ((residue p d n).comp φ) d (hu n)) (by
    intro x hx
    apply RingHom.mem_ker.mp
    apply (show (awayIdeal p d) ^ n ≤ RingHom.ker _ from ?_) hx
    calc
      _ = Ideal.span {((p : Localization.Away d) ^ n)} := Ideal.span_singleton_pow _ _
      _ ≤ _ := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
          map_pow, map_natCast]
        exact pow_cast_zero p d n)
```

</details>

**`completedAwayFrob`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 125–128](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L125-L128)  
Assembles the maps `frobLevel n` into an endomorphism of the $`p`$-adic completion of $`R[1/d]`$.

<details><summary>Lean code</summary>

```lean
private def completedAwayFrob :
    AdicCompletion (awayIdeal p d) (Localization.Away d) →+*
      AdicCompletion (awayIdeal p d) (Localization.Away d) :=
  liftLevels _ _ (frobLevel p d φ hu) (fun h => frobLevel_compatible p d φ hu h)
```

</details>

*The rings of the prism* ([`PrimitivePurity/Infinite/Defs/Completion.lean`, line 148](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L148-L148)):

```lean
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)
```

#### `AEt`

[`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 150–151](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L150-L151) · Paper: line 524; lines 1896, 1905

```lean
/-- The p-completion of A[1/d]. -/
abbrev AEt := AdicCompletion (awayIdeal p P.d) (Localization.Away P.d)
```

**Reads:** $`A\langle 1/I\rangle`$: the $`p`$-adic completion of $`A[1/d]`$ (first invert $`d`$, then complete; `awayIdeal p P.d` is the ideal $`(p)`$ of $`A[1/d]`$).

**Note:** The paper's completions are derived (line 519); $`A[1/d]`$ is noetherian, so the derived $`p`$-adic completion is the classical one used here.

#### `ALocEt`

[`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 153–156](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L153-L156) · Paper: line 524; line 1907

```lean
/-- The p-completion of the localization of the complete local ring at d. -/
abbrev ALocEt (q : P.Ass) :=
  AdicCompletion (awayIdeal p (algebraMap A (P.ALoc q) P.d))
    (Localization.Away (algebraMap A (P.ALoc q) P.d))
```

**Reads:** $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$: the $`p`$-adic completion of $`A_{L_\mathfrak{p}}[1/d]`$.

**Note:** As for `AEt`: $`A_{L_\mathfrak{p}}[1/d]`$ is noetherian, so derived and classical completion agree.

**`dEt`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, line 158](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L158-L158)  
The image of $`d`$ in $`A\langle 1/I\rangle`$.

<details><summary>Lean code</summary>

```lean
abbrev dEt : P.AEt := algebraMap A P.AEt P.d
```

</details>

**`locToLocEt`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, line 160](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L160-L160)  
The canonical map $`A_{L_\mathfrak{p}} \to A_{L_\mathfrak{p}}\langle 1/I\rangle`$.

<details><summary>Lean code</summary>

```lean
abbrev locToLocEt (q : P.Ass) : P.ALoc q →+* P.ALocEt q := algebraMap _ _
```

</details>

**`dLocEt`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, line 162](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L162-L162)  
The image of $`d`$ in $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$.

<details><summary>Lean code</summary>

```lean
abbrev dLocEt (q : P.Ass) : P.ALocEt q := P.locToLocEt q (algebraMap A (P.ALoc q) P.d)
```

</details>

#### `etToLocEt`

[`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 170–172](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L170-L172) · Paper: line 1907

```lean
/-- The étale chart map induced on p-completions by localization. -/
def etToLocEt (q : P.Ass) : P.AEt →+* P.ALocEt q :=
  adicMap _ _ (etMap P.d P.ALoc q) (padicIdeal_le_comap _)
```

**Reads:** the map $`A\langle 1/I\rangle \to A_{L_\mathfrak{p}}\langle 1/I\rangle`$: the $`p`$-adic completion (`adicMap`) of the localization map $`A[1/d] \to A_{L_\mathfrak{p}}[1/d]`$.

#### `etToLocEt_comp_algebraMap` (lemma)

[`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 174–176](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L174-L176)

```lean
lemma etToLocEt_comp_algebraMap (q : P.Ass) :
    (P.etToLocEt q).comp (algebraMap A P.AEt) =
      (P.locToLocEt q).comp (algebraMap A (P.ALoc q)) :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** $`A \to A\langle 1/I\rangle \to A_{L_\mathfrak{p}}\langle 1/I\rangle`$ equals $`A \to A_{L_\mathfrak{p}} \to A_{L_\mathfrak{p}}\langle 1/I\rangle`$.

**`etToLocEt_d`** (lemma) · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, line 184](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L184-L184)  
`etToLocEt` sends $`d`$ to $`d`$.

<details><summary>Lean code</summary>

```lean
lemma etToLocEt_d (q : P.Ass) : P.etToLocEt q P.dEt = P.dLocEt q :=
  ...  -- proof omitted here (Lean checks it)
```

</details>

**`locToLocEt_d`** (lemma) · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 187–188](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L187-L188)  
$`A_{L_\mathfrak{p}} \to A_{L_\mathfrak{p}}\langle 1/I\rangle`$ sends $`d`$ to $`d`$ (by definition: `rfl`).

<details><summary>Lean code</summary>

```lean
lemma locToLocEt_d (q : P.Ass) :
    P.locToLocEt q (algebraMap A (P.ALoc q) P.d) = P.dLocEt q := rfl
```

</details>

**`unitEtLevel`** (lemma) · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, line 190](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L190-L190)  
$`\varphi(d)`$ is a unit in $`A[1/d]/p^n`$, for every $`n`$ (by `isUnit_φ_d`); `φEt` needs it.

<details><summary>Lean code</summary>

```lean
private lemma unitEtLevel (n : ℕ) : IsUnit (residue p P.d n (P.φ P.d)) :=
  ...  -- proof omitted here (Lean checks it)
```

</details>

**`unitLocEtLevel`** (lemma) · *plumbing* · [`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 195–197](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L195-L197)  
The same for $`A_{L_\mathfrak{p}}[1/d]/p^n`$; `φLocEt` needs it.

<details><summary>Lean code</summary>

```lean
private lemma unitLocEtLevel (q : P.Ass) (n : ℕ) :
    IsUnit (residue p (algebraMap A (P.ALoc q) P.d) n
      (P.φALoc q (algebraMap A (P.ALoc q) P.d))) :=
  ...  -- proof omitted here (Lean checks it)
```

</details>

#### `φEt`

[`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 203–204](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L203-L204) · Paper: line 1896

```lean
/-- Frobenius on the completed étale ring, lifted from all its finite levels. -/
def φEt : P.AEt →+* P.AEt := completedAwayFrob p P.d P.φ P.unitEtLevel
```

**Reads:** the Frobenius of $`A\langle 1/I\rangle`$: on each level $`A[1/d]/p^n`$ the map $`a/d^k \mapsto \varphi(a)/\varphi(d)^k`$ (`frobLevel`; $`\varphi(d)`$ is a unit there by `unitEtLevel`), assembled over all $`n`$.

**Note:** The lemmas below show that it extends $`\varphi_A`$ and commutes with `etToLocEt`.

#### `φLocEt`

[`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 206–208](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L206-L208)

```lean
/-- Frobenius on the completed overlap, induced by the complete local Frobenius. -/
def φLocEt (q : P.Ass) : P.ALocEt q →+* P.ALocEt q :=
  completedAwayFrob p _ (P.φALoc q) (P.unitLocEtLevel q)
```

**Reads:** the Frobenius of $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$, built in the same way from `φALoc`.

#### `algebraMap_comp_φEt` (lemma)

[`PrimitivePurity/Infinite/Defs/Completion.lean`, line 210](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L210-L210)

```lean
lemma algebraMap_comp_φEt : (algebraMap A P.AEt).comp P.φ = P.φEt.comp (algebraMap A P.AEt) :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** the Frobenius `φEt` of $`A\langle 1/I\rangle`$ extends $`\varphi_A`$.

#### `locToLocEt_comp_φALoc` (lemma)

[`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 213–214](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L213-L214)

```lean
lemma locToLocEt_comp_φALoc (q : P.Ass) :
    (P.locToLocEt q).comp (P.φALoc q) = (P.φLocEt q).comp (P.locToLocEt q) :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** $`A_{L_\mathfrak{p}} \to A_{L_\mathfrak{p}}\langle 1/I\rangle`$ commutes with the Frobenius maps.

#### `etToLocEt_comp_φEt` (lemma)

[`PrimitivePurity/Infinite/Defs/Completion.lean`, lines 217–218](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Completion.lean#L217-L218)

```lean
lemma etToLocEt_comp_φEt (q : P.Ass) :
    (P.etToLocEt q).comp P.φEt = (P.φLocEt q).comp (P.etToLocEt q) :=
  ...  -- proof omitted here (Lean checks it)
```

**Reads:** $`A\langle 1/I\rangle \to A_{L_\mathfrak{p}}\langle 1/I\rangle`$ commutes with the Frobenius maps.

### 2G. Frobenius tuples at the infinite level: $`\mathcal{G}^\varphi_{(A,I)}`$ (Def. 3.22, $`n = \infty`$)

The paper's definition is the one quoted in §2E, with $`n = \infty`$. These definitions do not reuse the finite-level
tuples of §2E, whose étale ring is a localization: here it is the completion $`A\langle 1/I\rangle`$.

*Variables of the declarations below* ([`PrimitivePurity/Infinite/Defs/Tuples.lean`, line 18](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L18-L18)):

```lean
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)
```

**`etOverlap`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 22–25](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L22-L25)  
Base change of weak Frobenius modules along $`A\langle 1/I\rangle \to A_{L_\mathfrak{p}}\langle 1/I\rangle`$.

<details><summary>Lean code</summary>

```lean
/-- Extend the étale component to a completed overlap. -/
def etOverlap (q : P.Ass) :
    WeakFrobMod P.φEt P.dEt ⥤ WeakFrobMod (P.φLocEt q) (P.dLocEt q) :=
  WeakFrobMod.baseChange (P.etToLocEt q) (P.etToLocEt_comp_φEt q) (P.etToLocEt_d q)
```

</details>

**`locOverlap`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 27–31](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L27-L31)  
Base change of weak Frobenius modules along $`A_{L_\mathfrak{p}} \to A_{L_\mathfrak{p}}\langle 1/I\rangle`$.

<details><summary>Lean code</summary>

```lean
/-- Extend the complete local component to the same overlap. -/
def locOverlap (q : P.Ass) :
    WeakFrobMod (P.φALoc q) (algebraMap A (P.ALoc q) P.d) ⥤
      WeakFrobMod (P.φLocEt q) (P.dLocEt q) :=
  WeakFrobMod.baseChange (P.locToLocEt q) (P.locToLocEt_comp_φALoc q) (P.locToLocEt_d q)
```

</details>

#### `InfFrobTuple`

[`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 35–39](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L35-L39) · Paper: lines 1901–1907

```lean
/-- Raw tuples glued by isomorphisms of weak Frobenius modules. -/
structure InfFrobTuple where
  et : WeakFrobMod P.φEt P.dEt
  loc : (q : P.Ass) → WeakFrobMod (P.φALoc q) (algebraMap A (P.ALoc q) P.d)
  glue : ∀ q, (P.etOverlap q).obj et ≅ (P.locOverlap q).obj (loc q)
```

**Reads:** a tuple $`(M_{ét}; M_\mathfrak{p}, \alpha_\mathfrak{p})`$: a weak Frobenius module $`M_{ét}`$ over $`A\langle 1/I\rangle`$, a weak Frobenius module $`M_\mathfrak{p}`$ over $`A_{L_\mathfrak{p}}`$ for every $`\mathfrak{p}`$, and isomorphisms of weak Frobenius modules $`\alpha_\mathfrak{p} : M_{ét} \otimes A_{L_\mathfrak{p}}\langle 1/I\rangle \cong M_\mathfrak{p} \otimes A_{L_\mathfrak{p}}\langle 1/I\rangle`$ (so the $`\alpha_\mathfrak{p}`$ respect Frobenius; E4).

#### `InfFrobTuple.Hom`

[`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 45–51](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L45-L51) · Paper: line 1909

```lean
/-- A morphism of tuples commutes with each gluing isomorphism. -/
@[ext]
structure Hom (X Y : InfFrobTuple P) where
  et : X.et ⟶ Y.et
  loc : ∀ q, X.loc q ⟶ Y.loc q
  comm : ∀ q, (P.etOverlap q).map et ≫ (Y.glue q).hom =
    (X.glue q).hom ≫ (P.locOverlap q).map (loc q)
```

**Reads:** morphisms: morphisms of weak Frobenius modules on $`M_{ét}`$ and on each $`M_\mathfrak{p}`$, commuting with the $`\alpha_\mathfrak{p}`$.

**`etProjection`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 63–66](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L63-L66)  
The functor $`(M_{ét}; M_\mathfrak{p}, \alpha_\mathfrak{p}) \mapsto M_{ét}`$.

<details><summary>Lean code</summary>

```lean
/-- Projection onto the étale Frobenius module. -/
def etProjection : InfFrobTuple P ⥤ WeakFrobMod P.φEt P.dEt where
  obj X := X.et
  map f := f.et
```

</details>

**`locProjection`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 68–72](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L68-L72)  
The functor $`(M_{ét}; M_\mathfrak{p}, \alpha_\mathfrak{p}) \mapsto M_\mathfrak{p}`$.

<details><summary>Lean code</summary>

```lean
/-- Projection onto the Frobenius module at an associated prime. -/
def locProjection (q : P.Ass) :
    InfFrobTuple P ⥤ WeakFrobMod (P.φALoc q) (algebraMap A (P.ALoc q) P.d) where
  obj X := X.loc q
  map f := f.loc q
```

</details>

#### `IsInfFrobTuple`

[`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 76–81](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L76-L81) · Paper: lines 1905–1906

```lean
/-- Each component is a finite projective Frobenius module. -/
def IsInfFrobTuple : ObjectProperty (InfFrobTuple P) := fun X =>
  (Module.Finite P.AEt X.et.M ∧ Module.Projective P.AEt X.et.M ∧
    IsFrobenius P.φEt P.dEt X.et) ∧ ∀ q,
      Module.Finite (P.ALoc q) (X.loc q).M ∧ Module.Projective (P.ALoc q) (X.loc q).M ∧
        IsFrobenius (P.φALoc q) (algebraMap A (P.ALoc q) P.d) (X.loc q)
```

**Reads:** $`M_{ét}`$ is finite projective over $`A\langle 1/I\rangle`$, each $`M_\mathfrak{p}`$ is finite projective over $`A_{L_\mathfrak{p}}`$, and all of them are Frobenius modules.

#### `InfFrobTupleCat`

[`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 83–84](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L83-L84) · Paper: line 1911

```lean
/-- The infinite-level tuple category of Definition 3.22. -/
abbrev InfFrobTupleCat := (IsInfFrobTuple P).FullSubcategory
```

**Reads:** $`\mathcal{G}^\varphi_{(A,I)}`$: the full subcategory of such tuples.

#### `InfFrobTupleCat.HasHeight`

[`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 86–90](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L86-L90) · Paper: line 1910

```lean
/-- A tuple has height in the interval `[a, b]` (so `a ≤ b`) when every complete local component does
(Definition 3.22, 1910; as for `FrobTuple.HasHeight`, the order of the endpoints is part of the predicate). -/
def InfFrobTupleCat.HasHeight {P : OrientedTransversalRegularPrism p A} (X : InfFrobTupleCat P)
    (a b : ℤ) : Prop :=
  a ≤ b ∧ ∀ q, PrimitivePurity.HasHeight (P.φALoc q) (algebraMap A (P.ALoc q) P.d) (X.obj.loc q) a b
```

**Reads:** $`a \le b`$, and every $`M_\mathfrak{p}`$ has Frobenius height in $`[a, b]`$.

**Note:** As `FrobTuple.HasHeight` in §2E; as in line 1910 the condition is on the $`M_\mathfrak{p}`$ only.

#### `infIntersectionSet`

[`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 92–96](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L92-L96) · Paper: lines 2161–2163

```lean
/-- The inverse image in the étale component of the product of the local images. -/
def infIntersectionSet {P : OrientedTransversalRegularPrism p A} (X : InfFrobTuple P) : Set X.et.M :=
  {e | ∀ q, ∃ x : (X.loc q).M,
    (X.glue q).hom.hom ((ModuleCat.extendRestrictScalarsAdj (P.etToLocEt q)).unit.app X.et.M e) =
      (ModuleCat.extendRestrictScalarsAdj (P.locToLocEt q)).unit.app (X.loc q).M x}
```

**Reads:** $`M_{ét} \cap \prod M_\mathfrak{p}`$: the $`e \in M_{ét}`$ such that for every $`\mathfrak{p}`$, $`\alpha_\mathfrak{p}(e \otimes 1) = x \otimes 1`$ for some $`x \in M_\mathfrak{p}`$ (an inverse image; no embedding of $`M_{ét}`$ is assumed).

#### `infEtBaseChange`

[`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 98–101](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L98-L101) · Paper: line 2146

```lean
/-- Tensor a Frobenius module over A with the completed étale ring. -/
noncomputable def infEtBaseChange :
    WeakFrobMod P.φ P.d ⥤ WeakFrobMod P.φEt P.dEt :=
  WeakFrobMod.baseChange (algebraMap A P.AEt) P.algebraMap_comp_φEt rfl
```

**Reads:** the tensor product functor $`M \mapsto M \otimes_A A\langle 1/I\rangle`$ on weak Frobenius modules over $`A`$.

#### `infLocBaseChange`

[`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 103–107](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L103-L107) · Paper: line 2147

```lean
/-- Tensor a Frobenius module over A with a complete local ring. -/
noncomputable def infLocBaseChange (q : P.Ass) :
    WeakFrobMod P.φ P.d ⥤ WeakFrobMod (P.φALoc q) (algebraMap A (P.ALoc q) P.d) :=
  WeakFrobMod.baseChange (algebraMap A (P.ALoc q))
    (RingHom.ext fun x => (P.φALoc_algebraMap q x).symm) rfl
```

**Reads:** the tensor product functor $`M \mapsto M \otimes_A A_{L_\mathfrak{p}}`$ on weak Frobenius modules over $`A`$.

**`infEtComparison`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 109–114](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L109-L114)  
From $`f : M \otimes_A A\langle 1/I\rangle \to E`$, the $`A`$-linear map $`M \to E`$, $`m \mapsto f(m \otimes 1)`$.

<details><summary>Lean code</summary>

```lean
/-- The canonical A-linear comparison with the étale piece, obtained by adjunction. -/
noncomputable def infEtComparison {M : WeakFrobMod P.φ P.d} {E : WeakFrobMod P.φEt P.dEt}
    (f : (infEtBaseChange P).obj M ⟶ E) :
    M.M ⟶ (ModuleCat.restrictScalars (algebraMap A P.AEt)).obj E.M :=
  (ModuleCat.extendRestrictScalarsAdj (algebraMap A P.AEt)).unit.app M.M ≫
    (ModuleCat.restrictScalars (algebraMap A P.AEt)).map f.hom
```

</details>

**`infBaseChangeGlue`** · *plumbing* · [`PrimitivePurity/Infinite/Defs/Tuples.lean`, lines 116–124](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Tuples.lean#L116-L124)  
The canonical isomorphism $`(M \otimes_A A\langle 1/I\rangle) \otimes A_{L_\mathfrak{p}}\langle 1/I\rangle \cong (M \otimes_A A_{L_\mathfrak{p}}) \otimes A_{L_\mathfrak{p}}\langle 1/I\rangle`$.

<details><summary>Lean code</summary>

```lean
/-- The canonical identification of the two iterated scalar extensions to the overlap. -/
noncomputable def infBaseChangeGlue (q : P.Ass) :
    ModuleCat.extendScalars.{u, u, u} (algebraMap A P.AEt) ⋙
        ModuleCat.extendScalars (P.etToLocEt q) ≅
      ModuleCat.extendScalars (algebraMap A (P.ALoc q)) ⋙
        ModuleCat.extendScalars (P.locToLocEt q) :=
  (ModuleCat.extendScalarsComp _ _).symm ≪≫
    eqToIso (congrArg (fun f => ModuleCat.extendScalars.{u, u, u} f)
      (P.etToLocEt_comp_algebraMap q)) ≪≫ ModuleCat.extendScalarsComp _ _
```

</details>

### 2H. Saturated Frobenius modules (Def. 3.3(1))

The paper's definition is Definition 3.3(1), quoted in §2D (“saturated”, line 1435).

#### `IsSaturatedModule`

[`PrimitivePurity/Infinite/Defs/Saturated.lean`, lines 14–22](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Saturated.lean#L14-L22) · Paper: line 1435

```lean
/-- A finite module regular for both elements and equal to the intersection of its two
localizations inside the localization at their product. The two power conditions clear
the respective denominators. -/
def IsSaturatedModule (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x y : R) : Prop :=
  let image := LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers (x * y)) M)
  Module.Finite R M ∧ IsSMulRegular M x ∧ IsSMulRegular M y ∧
    ∀ z : LocalizedModule (Submonoid.powers (x * y)) M,
      (∃ k : ℕ, x ^ k • z ∈ image) → (∃ l : ℕ, y ^ l • z ∈ image) → z ∈ image
```

**Reads:** $`M`$ is finitely generated, $`x`$- and $`y`$-torsionfree, and $`M = M[1/x] \cap M[1/y]`$ inside $`M[1/xy]`$: every $`z \in M[1/xy]`$ with $`x^k z \in M`$ for some $`k`$ (i.e. $`z \in M[1/x]`$) and $`y^l z \in M`$ for some $`l`$ (i.e. $`z \in M[1/y]`$) lies in $`M`$. Here $`M`$ stands for its image in $`M[1/xy]`$ (`image`).

*Variables of the declarations below* ([`PrimitivePurity/Infinite/Defs/Saturated.lean`, line 24](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Saturated.lean#L24-L24)):

```lean
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)
```

#### `IsSaturatedFrob`

[`PrimitivePurity/Infinite/Defs/Saturated.lean`, lines 26–28](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Saturated.lean#L26-L28) · Paper: lines 1435, 1440

```lean
/-- Frobenius modules with saturated underlying module. -/
def IsSaturatedFrob : CategoryTheory.ObjectProperty (WeakFrobMod P.φ P.d) := fun X =>
  IsFrobenius P.φ P.d X ∧ IsSaturatedModule A X.M (p : A) P.d
```

**Reads:** a Frobenius module over $`A`$ whose module is saturated for $`x = p`$, $`y = d`$.

#### `CohSatFrob`

[`PrimitivePurity/Infinite/Defs/Saturated.lean`, lines 30–31](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/PrimitivePurity/Infinite/Defs/Saturated.lean#L30-L31) · Paper: line 1440

```lean
/-- The full subcategory of saturated Frobenius modules over A. -/
abbrev CohSatFrob := (IsSaturatedFrob P).FullSubcategory
```

**Reads:** $`\mathrm{Coh}^\varphi_{\mathrm{sat}}(A)`$: the full subcategory of saturated Frobenius modules over $`A`$.

## Part 3. Conventions and readings

Where the Lean statements read the paper in a particular way. Each line is a short form of an entry of
[`docs/DEVIATIONS.md`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/docs/DEVIATIONS.md), which gives the details.

| Label | Reading | Where |
|---|---|---|
| V1 | $`I = (d)`$ is principal, with a chosen generator $`d`$; the paper reduces to this case Zariski-locally (line 1949) | `OrientedTransversalRegularPrism` (§2A) |
| V2 | the prism need not lie over $`W(k)`$: the theorems are stated for more prisms | §2A |
| V3 | for finite $`n`$, $`A\langle 1/I\rangle/p^n`$ is $`(A/p^n)[1/d]`$ and $`A_{L_\mathfrak{p}}\langle 1/I\rangle/p^n`$ is $`(A_{L_\mathfrak{p}}/p^n)[1/d]`$ (canonically isomorphic rings) | §2A, §2E |
| V4 | the index set is $`\mathrm{Ass}_A(A/(p,d))`$, in canonical bijection with $`\mathrm{Ass}_{\overline{A}}(\overline{A}/p\overline{A})`$ (Construction 2.15(2)) | `Ass` (§2A) |
| V5 | “its composition with the tensor product functor is equal to the identity functor” is a natural isomorphism | §1a, §1b |
| V6 | $`\varphi^{\ast}M[1/I]`$ is $`R[1/d] \otimes_{R,\varphi} M`$, canonically isomorphic to $`(R \otimes_{R,\varphi} M)[1/d]`$ | `frobPullbackInvert` (§2C) |
| V7 | “$`M/IM`$ generically locally free over $`A/(p^n, I)`$”: $`M_Q/dM_Q`$ is free over $`B_Q/dB_Q`$ at every prime $`Q`$ minimal over $`d`$ | `IsReflexive` (§2D) |
| V8 | the δ-structure is encoded by its Frobenius lift $`\varphi`$ ($`A`$ is $`p`$-torsionfree; [BS22, Rmk. 2.2]) | §2A |
| V9 | the Frobenius of $`A_{L_\mathfrak{p}}`$ is constructed explicitly, and proved to be the unique compatible one | `φALoc` (§2A, §2B) |
| V10 | Theorem 3.29 assumes that $`\varphi_A`$ is finite; this holds for framed regular prisms (Proposition 2.8(i)), but not for every transversal regular prism (E8) | §1c |
| U1 | Theorem 3.23, “natural”: $`F`$ is pinned down by clause 3 ($`F(X) = M_{ét} \cap \prod M_\mathfrak{p}`$); no other naturality (in the prism or in $`n`$) is asserted | §1a, §1b |
| U2 | Theorem 3.23 holds for all $`n \in \mathbb{N}`$, including $`n = 0`$ (where $`A/p^0A = 0`$ and it is trivial) | §1a, §1b |
| U3 | Theorem 3.29: $`F`$ is pinned down as in U1 (line 2161) | §1c |
| U4 | Theorem 3.29, “naturally sends $`M`$ onto $`M_{ét}`$”: a natural isomorphism of Frobenius modules $`M \otimes_A A\langle 1/I\rangle \cong M_{ét}`$ | §1c |
| U5 | Theorem 3.29: the natural injections $`\iota_\mathfrak{p}`$ are compatible with $`\eta`$ and $`\alpha_\mathfrak{p}`$ over $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$ (lines 2234–2237) | §1c |

The same file lists the changes of proof route (R1, R2: the proofs of Lemmas 3.25 and 3.24; R3: Steps 1, 3, 4 and 5
of the proof of Theorem 3.29); they do not affect any statement.

**Errata.** [`docs/ERRATA.md`](https://github.com/ghy-umn/Primitive_Purity_Lean/blob/main/docs/ERRATA.md) lists the errata of arXiv:2606.22637v1 found during the formalization
(E1–E21). Those that bear on how the statements read: E4 (line 1907: $`M_{L_\mathfrak{p}}`$ should be
$`M_\mathfrak{p}`$; §2E), E12 (line 1440: notation for reflexive *Frobenius* modules; §2D), E14 (line 449 calls
$`A_{L_\mathfrak{p}}`$ the $`p`$-complete localization; the Lean definition follows Construction 2.15, the
$`(p,I)`$-adic completion of $`A_\mathfrak{P}`$; §2A), E16 (the intersection $`M_{ét} \cap M_\mathfrak{p}`$ read as an
inverse image; §2E), and E19, E20 (the gaps in the proof of Theorem 3.29 that lead to V10; §1c).
