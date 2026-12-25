# Primitive purity for Frobenius modules over prisms, in Lean
[![Build and axioms](https://github.com/ghy-umn/Primitive_Purity_Lean/actions/workflows/build.yml/badge.svg)](https://github.com/ghy-umn/Primitive_Purity_Lean/actions/workflows/build.yml)
[![Comparator](https://github.com/ghy-umn/Primitive_Purity_Lean/actions/workflows/comparator.yml/badge.svg)](https://github.com/ghy-umn/Primitive_Purity_Lean/actions/workflows/comparator.yml)

Below is a machine-checked formalization in [Lean 4](https://lean-lang.org/) of Primitive Purity of Frobenius modules, namely Theorem 3.23 and, under one additional
hypothesis, Theorem 3.29 of

> Haoyang Guo, *Ogus's conjecture on F-isocrystals*, [arXiv:2606.22637v1](https://arxiv.org/abs/2606.22637v1).

Both are stated for oriented prisms: `I = (d)` with a chosen generator `d` (deviation V1; the paper's proof reduces
to this case Zariski-locally).

- **Theorem 3.23** (primitive purity at finite level), in its linear and its Frobenius form: for a transversal
  regular prism `(A, (d))` and `n ∈ ℕ`, there is a fully faithful functor `F` from tuples `𝒢_{(A,I),n}` to reflexive modules
  over `A/pⁿA`, given by `F(X) = M_ét ∩ ∏ M_𝔭`, whose composite with the tensor product functor is isomorphic to the identity. In the Frobenius form, this functor is defined on Frobenius tuples and preserves Frobenius heights.
- **Theorem 3.29** (primitive purity at infinite level), **under the additional hypothesis that the Frobenius `φ_A`
  of the prism is finite**: a faithful, height-preserving functor from Frobenius tuples at infinite level to
  saturated Frobenius modules over `A`, satisfying the étale comparison and the local injections.
  The additional hypothesis holds for framed regular prisms (Proposition 2.8(i) of the paper).

Every proof is complete: there is no `sorry` outside `Challenge/` (which holds the statements to compare against,
see below), and the theorems depend only on the three standard axioms of Lean's mathematics library (`propext`,
`Classical.choice`, `Quot.sound`).

## How to read this formalization

**Start with the [reading guide](docs/READING-GUIDE.md)** (also as [HTML](docs/READING-GUIDE.html): download it and
open it in a browser; the formulas need an internet connection). It is written for mathematicians who know the paper
but not Lean: it explains the Lean notation that occurs, and puts the paper's text next to each Lean statement and
definition.

To check that the formalization proves what the paper says, a reader needs to read **12 files, about 1,900 lines:
the statements and the definitions they use.** Everything after `:=` in a theorem is a proof, which Lean checks
mechanically. The theorem files import the proof files, and the last line of one of them
(`PrimitivePurity/Proofs/InfiniteLevel.lean`) raises the priority of an instance, which the comment there explains.
What makes it safe not to read the proof files is the comparator (below): it checks that each statement,
elaborated with only the definition files imported, is exactly the one proved. The statements also use Mathlib's
definitions, and the reading guide explains those when they occur.

Comments in the Lean files and the docs cite the paper by line numbers of `Ogus.tex` (namely the TeX source of
arXiv:2606.22637v1), and also by the numbers of definitions and theorems.

| Paper | Lean file | Lean name |
|---|---|---|
| Theorem 3.23, linear version | [`PrimitivePurity/Statements/Thm323.lean`](PrimitivePurity/Statements/Thm323.lean) | `PrimitivePurity.primitivePurity` |
| Theorem 3.23, Frobenius version with heights | [`PrimitivePurity/Statements/Thm323Frobenius.lean`](PrimitivePurity/Statements/Thm323Frobenius.lean) | `PrimitivePurity.primitivePurity_frobenius` |
| Theorem 3.29 (with `φ_A` finite) | [`PrimitivePurity/Infinite/Statements/Thm329.lean`](PrimitivePurity/Infinite/Statements/Thm329.lean) | `PrimitivePurity.primitivePurity_infinite` |
| Def. 2.6, Construction 2.15, Prop. 2.16: prisms and their complete local rings | [`Defs/Prism.lean`](PrimitivePurity/Defs/Prism.lean), [`Defs/CompletedFrobenius.lean`](PrimitivePurity/Defs/CompletedFrobenius.lean) | `OrientedTransversalRegularPrism`, `ALoc`, `φALoc` |
| Def. 3.1: (weak) Frobenius modules, heights | [`Defs/FrobeniusModule.lean`](PrimitivePurity/Defs/FrobeniusModule.lean) | `WeakFrobMod`, `IsFrobenius`, `HasHeight` |
| Def. 3.3(2): reflexive modules over `A/pⁿ` | [`Defs/Reflexive.lean`](PrimitivePurity/Defs/Reflexive.lean) | `IsReflexive`, `CohRefl` |
| Def. 3.22: tuples `𝒢_{(A,I),n}`, `𝒢^φ_{(A,I),n}`; the tensor product functor | [`Defs/Tuples.lean`](PrimitivePurity/Defs/Tuples.lean), [`Defs/BaseChangeFrob.lean`](PrimitivePurity/Defs/BaseChangeFrob.lean) | `WeakTuple`, `IsTuple`, `baseChange`, `baseChangeFrob` |
| Def. 3.22 at infinite level: `A⟨1/I⟩`, `A_{L_𝔭}⟨1/I⟩`, Frobenius tuples `𝒢^φ_{(A,I)}` | [`Infinite/Defs/Completion.lean`](PrimitivePurity/Infinite/Defs/Completion.lean), [`Infinite/Defs/Tuples.lean`](PrimitivePurity/Infinite/Defs/Tuples.lean) | `AEt`, `ALocEt`, `InfFrobTuple`, `IsInfFrobTuple` |
| Def. 3.3(1): saturated Frobenius modules `Coh^φ_sat(A)` | [`Infinite/Defs/Saturated.lean`](PrimitivePurity/Infinite/Defs/Saturated.lean) | `IsSaturatedModule`, `CohSatFrob` |

The other modules contain proofs: `PrimitivePurity/Proofs/FiniteLevel.lean` (Theorem 3.23),
`PrimitivePurity/Proofs/InfiniteLevel.lean` (Theorem 3.29, and at its end the instance-priority line mentioned
above), and supporting lemmas under `PrimitivePurity/Proofs/`. In addition, `PrimitivePurity/Examples/` shows that the hypotheses
can be satisfied at the Breuil–Kisin prism `(ℤ_p⟦X⟧, (X − p))`.

## The three theorems

In words (the reading guide goes through each clause, with the paper's text):

**Theorem 3.23, linear version.** Let $`p`$ be a prime, $`(A, (d))`$ a transversal regular prism and
$`n \in \mathbb{N}`$; write $`B = A/p^nA`$.
1. For every reflexive $`B`$-module $`M`$, the tuple $`(M[1/d];\ (M \otimes_B A_{L_\mathfrak{p}}/p^n,\ \text{canonical } \alpha_\mathfrak{p})_\mathfrak{p})`$
   lies in $`\mathcal{G}_{(A,I),n}`$, so the tensor product functor $`\mathrm{Coh}_{\mathrm{refl}}(B) \to \mathcal{G}_{(A,I),n}`$ is defined.
2. There are a fully faithful functor $`F : \mathcal{G}_{(A,I),n} \to \mathrm{Coh}_{\mathrm{refl}}(B)`$ and a natural
   isomorphism $`\eta : (\text{tensor product}) \circ F \cong \mathrm{id}`$, both sides regarded as functors from
   $`\mathcal{G}_{(A,I),n}`$ to tuples,
3. such that for every tuple $`X = (M_{ét}; (M_\mathfrak{p}, \alpha_\mathfrak{p}))`$ the map
   $`F(X) \to F(X)[1/d] \to M_{ét}`$ induced by $`\eta_X`$ is injective with image $`M_{ét} \cap \prod M_\mathfrak{p}`$.

**Theorem 3.23, Frobenius version.** The same for Frobenius modules and Frobenius tuples (with $`\eta`$ an
isomorphism of Frobenius tuples), and in addition: for integers $`a \le b`$, if every $`M_\mathfrak{p}`$ of $`X`$
has Frobenius height in $`[a, b]`$, then so does $`F(X)`$.

**Theorem 3.29, for finite $`\varphi_A`$.** Let $`(A, (d))`$ be a transversal regular prism whose Frobenius
$`\varphi_A`$ is finite. There is a faithful functor $`F : \mathcal{G}^\varphi_{(A,I)} \to \mathrm{Coh}^\varphi_{\mathrm{sat}}(A)`$ such that
1. $`F`$ preserves Frobenius heights;
2. there is a natural isomorphism of Frobenius modules $`\eta_X : F(X) \otimes_A A\langle 1/I\rangle \cong M_{ét}`$;
3. the induced map $`F(X) \to M_{ét}`$ is injective with image $`M_{ét} \cap \prod M_\mathfrak{p}`$;
4. for every $`\mathfrak{p}`$ there is a natural map of Frobenius modules
   $`\iota_\mathfrak{p} : F(X) \otimes_A A_{L_\mathfrak{p}} \to M_\mathfrak{p}`$ which is injective, becomes an
   isomorphism after base change to $`A_{L_\mathfrak{p}}\langle 1/I\rangle`$, and is compatible there with
   $`\eta_X`$ and $`\alpha_\mathfrak{p}`$.

These are the exact Lean statements, copied from the files above (each is proved by a one-line `by exact …` that
calls the proof file).

<details>
<summary>Theorem 3.23, linear version</summary>

```lean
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
            intersectionSet (P.dModP n) (P.ALocModP n) X.obj
```

Proof: `:= by exact …` in [`PrimitivePurity/Statements/Thm323.lean`](PrimitivePurity/Statements/Thm323.lean).

</details>

<details>
<summary>Theorem 3.23, Frobenius version with heights</summary>

```lean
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
          HasHeight (P.frobData n).φB (P.dModP n) (F.obj X).obj a b
```

Proof: `:= by exact …` in [`PrimitivePurity/Statements/Thm323Frobenius.lean`](PrimitivePurity/Statements/Thm323Frobenius.lean).

</details>

<details>
<summary>Theorem 3.29, for finite <code>φ_A</code></summary>

```lean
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
                  ((P.locOverlap q).map (ιq.app X)).hom
```

Proof: `:= by exact …` in [`PrimitivePurity/Infinite/Statements/Thm329.lean`](PrimitivePurity/Infinite/Statements/Thm329.lean).

</details>

## Checking it yourself

Requirements: Linux or macOS, about 12 GB of disk, 32 GB of RAM (one file needs about 22 GB while it compiles),
and git 2.29 or later (this repository uses SHA-256 commit ids). Install Lean's version manager [elan](https://github.com/leanprover/elan); it reads the pinned Lean
version (`v4.37.0-rc1`) from `lean-toolchain`. Then:

```sh
git clone https://github.com/ghy-umn/Primitive_Purity_Lean.git
cd Primitive_Purity_Lean
lake exe cache get    # download the pre-built Mathlib (a few GB)
lake build            # check every proof (about an hour on 32 cores)
lake env lean scripts/Axioms.lean
```

`lake build` must end with `Build completed successfully`. On the way it prints six style warnings of Lean's linter
from two proof files (unused variable names, `letI` where `let` would do); they do not affect what is proved. The
last command prints the axioms of the three theorems and of the Breuil–Kisin example; each line must read
`[propext, Classical.choice, Quot.sound]`.

**Lean comparator.** [`Challenge/`](Challenge) contains the three theorem files as the author approved them: they import
only the definition files, and their proofs are `sorry`. This is because, Lean's comparator, built into Lake, builds the challenge
and the library separately and checks the following mechanically: 
(1) the library's theorems have exactly the same statements as those in challenge, including every
definition they use, recursively;
(2) the library use no axioms beyond the three standard ones;
(3) and that Lean's kernel accepts the proofs. 
Its guarantee assumes a clean build, which it performs itself inside a sandbox, so run it in a
fresh clone after `lake exe cache get` only:

```sh
lake comparator --paranoid    # reads comparator.json
```

`--paranoid` also replays the proofs through five further independent kernels (`leanchecker --paranoid`, `lean4lean`,
`nanoda`, `con-leche`, `con-ron`). `lean4lean` alone needs about 70 GB of RAM here; on a smaller machine,
`lake comparator --config ci/comparator-ci.json` runs all the others. The sandbox needs
[bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`) with support for `--clearenv`; where it is not
available, `--inadvisably-no-sandbox` skips the sandbox, which only protects against hostile build scripts.

Our run of `lake comparator --paranoid` accepted, with all six kernels (32 cores, 120 GB of RAM, about five hours).
The files it checked differ from this repository's only in comments and in the lakefile line `allowNonModules = true`,
which only silences a warning. Two departures from the recommended setup: it reused an existing build of the same
sources instead of building from scratch, and it ran with `--inadvisably-no-sandbox`, because the bubblewrap on our
cluster is too old.

The GitHub workflows in `.github/workflows/` run the build with the axiom check, and the comparator without
`lean4lean`, on demand (Actions tab). GitHub's hosted machines have less memory than the largest file needs, so the
workflows add swap space and are slow.

## Errata and deviations

The formalization recorded 21 errata in the printed text ([`docs/ERRATA.md`](docs/ERRATA.md)): 16 confirmed by an
independent check (3 of them typos) and 5 candidates (3 of them typos). None affects the statement of Theorem 3.23:
the steps of its proof that they concern are repaired. Two (E19, E20) are gaps in the proof of Theorem 3.29 for
arbitrary prisms, which is why the Lean statement assumes that the Frobenius structure `φ_A` of the prism `(A,I)` is finite.

The Lean statements differ from the printed text in 10 deliberate ways (V1–V10) and fix 5 readings of text that
leaves a choice (U1–U5); [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md) lists them, and the places where the Lean proofs
take a different route from the printed ones (R1–R3). The author decided each statement deviation and reading
before the statements were frozen; V10 was added for Theorem 3.29 after the gaps E19 and E20 were found. The most
visible are V1 (the ideal `I = (d)` is principal, with a chosen generator), V5 ("equal to the identity functor"
read as a natural isomorphism) and V10 (`φ_A` finite in Theorem 3.29).

## Dependencies

| | Version |
|---|---|
| Lean | `v4.37.0-rc1` |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | commit `6b934b0b2183659763bd0716608b0d4dd9a81cb4` |
| [The Stacks Project in Lean](https://github.com/AxiomMath/Stacks) (AxiomMath) | commit `0fda22615cc667db43a1f335ab21abba659c976e` |

Results taken from the Stacks library rather than proved here: Cohen–Macaulay dimension theory
(`StacksFrontier.RingTheory.CohenMacaulay.Dimension`), miracle flatness (`StacksFrontier.RingTheory.Flat.MiracleFlatness`)
and regular local rings (`StacksFrontier.RingTheory.RegularLocalRing.Basic`, `.Criteria`). They come from that
library's `StacksFrontier` tier, which is written by AI agents and not yet reviewed by humans; like everything
else, their proofs are checked by Lean's kernel. They are used only in proofs: no statement or definition file
imports the Stacks library. Everything else beyond Mathlib is proved in this repository.

## How this formalization was made, aka acknowledgement
This is an experimental project of the author trying to lean-verify an elementary yet cornerstone part of his preprint [arXiv:2606.22637v1]. Different from some fields of mathematics, p-adic geometry has become extremely technical with new theories being built in the neck-breaking fast way. For the author, understanding the main ideas of an article in his field is usually not impossible if with patience, yet being technically capable with the details is a process that takes time and may come with flaws (despite being also one of the most enjoyable experiences). So it becomes a realistic problem, for him and likely for many researchers/readers, to both capture the main ideas of an article, and also put a faith on the correctness of the technical development.

The Lean formalization offers a great tool to potentially solve the second problem, and with the capability of LLMs nowadays, it becomes even possible to achieve it in a minimalistic way. This leads to the author's attempt to work out a lean verification of results in his article, which are technical yet light (no infinity category, no condensed mathematics, but just commutative algebra over p-adic rings). 
And after the entire process, it is a delight of the author to see the results mentioned above formally verified, up to acceptable mistakes and errors.
The conclusion is that it is definitely a doable task to achieve a Lean formulation for the results in this article with the help of AI, yet the human still bear the mission of checking the correctness of the Lean statements and definitions.
The latter does not produce a big problem for this project due to its algebraic nature, but honestly could be a demanding task for those topics that assume or build more complicated mathematical theories (for example those relies on infinite category, at least up to 2026.12). 

Now we explain the workflow.
The Lean code of this formalization was written entirely by AI agents under the author's direction, following Scott Armstrong's workflow for
formalizing research papers with AI agents
([LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills), CC BY 4.0). Its
central rule is that the statements are fixed independently of the proofs. AI agents drafted the Lean statements
and every definition they use; independent AI audits compared them with the paper.
Then the author reviewed the Lean statements side by
side with the paper, decided every deviation and reading, and approved them.
Here, it worth mentioning that it took the author several days of normal working hours to review the statements and the definitions in this project, in order to ensure that they are correctly formulated in Lean. Yet considering the author had zero background in Lean code beforehand, this process is not really that slow.

At the same time, proof development ran alongside this
review and was completely generated by AI agents (following the strategy of the original article). 
The final proofs were attached only to the approved statement files: a script compared them with the
approved files byte for byte, and Lean's comparator confirmed independently that the library proves exactly the
approved statements. (The files published here differ from the approved ones only in comments, with the author's
approval.) A final independent audit reviewed the result. This entire process took a little more than two weeks of continuous work.

AI tools used: [Claude Code](https://claude.com/claude-code) (Anthropic; Claude Opus 5.5) coordinated the work, ran
audits and wrote some of the proofs; [OpenAI Codex](https://openai.com/codex/) (GPT-6.2) drafted statements, most of
the proofs, and audits.

Finally, the author thanks Wiesława Nizioł for mentioning the workflow of Armstrong in her social media, and thanks Zhiling Gu for helping the author set up the compute server, for explaining technical stuff, and for suggesting useful improvements in this entire process.

## License and citation

The Lean code and documentation are released under the [Apache License 2.0](LICENSE). Copyright 2026 Haoyang Guo.

If you use this formalization, please cite the paper and, if appropriate, this repository (see
[`CITATION.cff`](CITATION.cff)):

```bibtex
@misc{Guo26,
  author        = {Guo, Haoyang},
  title         = {Ogus's conjecture on {F}-isocrystals},
  year          = {2026},
  eprint        = {2606.22637},
  archivePrefix = {arXiv},
  doi           = {10.48550/arXiv.2606.22637},
  url           = {https://arxiv.org/abs/2606.22637},
}
```
