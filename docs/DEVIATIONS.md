# Deviations and readings

Source: H. Guo, *Ogus's conjecture on F-isocrystals*, [arXiv:2606.22637v1](https://arxiv.org/abs/2606.22637v1).
Numbers in parentheses are line numbers of the file `Ogus.tex` in the arXiv v1 source, which the Lean comments also
cite.

This page lists every deliberate difference between the Lean statements and the printed text, and every place where
the printed text left a choice that the Lean statement had to make, and every place where the Lean proof takes a
different route from the printed one. The author decided each statement deviation and reading before the statements
were frozen; V10 was added for Theorem 3.29 after the gaps E19 and E20 in its printed proof were found. Mistakes found
in the printed text are listed separately in [`ERRATA.md`](ERRATA.md).

## Statement deviations

| # | Where | The Lean statement reads | Effect on the statement |
|---|---|---|---|
| V1 | Thm 3.23 (1915), proof (1949) | `I = (d)` is principal, with a chosen generator `d` (`OrientedTransversalRegularPrism`) | covers oriented prisms only; the paper's proof reduces to this case Zariski-locally (1949) |
| V2 | convention (506) | the prism need not lie over `W(k)` | stronger: the theorems are stated for more prisms |
| V3 | Def 3.22 (1905–1907) | `A⟨1/I⟩/pⁿ` as `(A/pⁿ)[1/d]`, and `A_{L_𝔭}⟨1/I⟩/pⁿ` as `(A_{L_𝔭}/pⁿ)[1/d]` | none for finite `n` (canonically isomorphic rings) |
| V4 | Def 3.22 (1902), Constr. 2.15(2) (895–899) | the index set is `Ass_A(A/(p,d))` instead of `Ass_{Ā}(Ā/pĀ)` | none (canonical bijection, Stacks 05DZ, as in the paper) |
| V5 | Thm 3.23 (1923) | "the composition … is equal to the identity functor" is read as a natural isomorphism `F ⋙ ι ⋙ BC ≅ ι` | the standard categorical reading; strict equality would depend on the chosen models of the tensor products |
| V6 | Def 3.1(1) (1412) | `φ_M : φ^*M[1/I] → M[1/I]`, with `φ^*M[1/I]` built as `R[1/d] ⊗_{R, φ} M` | none (canonically isomorphic to `(R ⊗_{R,φ} M)[1/d]`) |
| V7 | Def 3.3(2) (1438) | "generically locally free over `A/(pⁿ,I)`" is read as: `M_Q/dM_Q` is free over `B_Q/dB_Q` for every prime `Q` minimal over `d` | these are the generic points of `Spec(B/dB)`; for these noetherian rings this is equivalent to local freeness on a dense open subset |
| V8 | Def 2.6, [BS22] | a δ-structure is encoded as a Frobenius lift `φ` with `p ∣ φ(a) − aᵖ` on a `p`-torsionfree ring | none ([BS22, Rmk 2.2]) |
| V9 | Prop 2.16(ii) (909) | the Frobenius of `A_{L_𝔭}` is constructed explicitly (localize `φ_A` at `𝔓`, extend to the `(p,d)`-adic completion), and proved to be the unique compatible lift | equals the paper's unique compatible δ-structure ([BS22, Lem 2.18]) |
| V10 | Thm 3.29 (2135) | an added hypothesis: the Frobenius `φ_A` is finite (`hφ : P.φ.Finite`) | the printed proof has gaps at Steps 3 and 5 for arbitrary prisms (errata E19, E20). Under this hypothesis the proof can be repaired (as it can, informally, when `A` is local); the Lean theorem covers finite `φ_A` only. The hypothesis holds for framed regular prisms (Proposition 2.8(i), line 684: `φ_A` is finite and faithfully flat), but not for every transversal regular prism (E8). No counterexample to the unrestricted statement is known. The Breuil–Kisin prism satisfies the hypothesis (`PrimitivePurity/Examples/BreuilKisinFiniteFrobenius.lean`) |

## Proof-route deviations (the statements are unaffected)

| # | Where | What replaces the printed argument | Reason |
|---|---|---|---|
| R1 | Lem 3.25, proof (1987–2013) | compute through `A_𝔓` (where `A_𝔓 ⊗_A A_𝔓 = A_𝔓`) and compare with the completion using `A_𝔓/(pⁿ,dᵏ) = A_{L_𝔭}/(pⁿ,dᵏ)` | repairs erratum E2; the Frobenius comparison is made on `d`-power-torsion quotients, not on whole lattices |
| R2 | Lem 3.24, proof (1969–1985) | finiteness from `M ⊆` a finitely generated module over a noetherian ring | repairs erratum E3 |
| R3 | Thm 3.29, proof (2155–2237) | Step 1: `M` is `p`-complete and `p`-torsionfree as a closed submodule of a complete, separated, `p`-torsionfree module (the paper cites [BMS18, Lem. 6.15] at line 2162 instead). Step 3: the Frobenius bounds at level `∞` as limits of the finite-level ones, using that `φ_*A` is finite projective. Step 4: saturation from the regrouped intersection, without Lemma 3.4. Step 5: compatible lifts from minimal full sublattices of height `[a,b]` (Du–Liu–Moon–Shimizu, Lem. 4.25) | repairs E19 and E20 under V10; avoids E1 |

## Readings of text that leaves a choice

| # | Where | Reading |
|---|---|---|
| U1 | Thm 3.23 (1918), "natural" | `F` is pinned down by clause 3 of the Lean statement: the canonical map `F X → M_ét` induced by the isomorphism `η` of clause 2 is injective, with image `M_ét ∩ ∏ M_𝔭` (as in the proof, 1927–1928, 1951). No naturality in the prism or in `n` is asserted (the paper specifies none) |
| U2 | Thm 3.23 (1915), `n ∈ ℕ` | all `n`, including `n = 0` (then `A/pⁿ` is the zero ring and the statement holds trivially) |
| U3 | Thm 3.29 (2138, 2161), "natural faithful functor … ↦ M" | `F` is pinned down as in U1: the map `F(X) → F(X) ⊗_A A⟨1/I⟩ ≅ M_ét` (through `η`) is injective, with image `M_ét ∩ ∏ M_𝔭`, the inverse image in `M_ét` of the local lattices (2161–2163) |
| U4 | Thm 3.29 (2146), "naturally sends `M` onto `M_ét`" | a natural isomorphism of Frobenius modules `M ⊗_A A⟨1/I⟩ ≅ M_ét` (as in V5; proved at 2221) |
| U5 | Thm 3.29 (2147, 2234–2237), the local injections | the natural injections `ι_𝔭 : M ⊗_A A_{L_𝔭} ↪ M_𝔭` are compatible with `η` and `α_𝔭` over `A_{L_𝔭}⟨1/I⟩`, so `ι_𝔭` is the canonical map of the proof |

[BS22]: B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022).
[BMS18]: B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018).
