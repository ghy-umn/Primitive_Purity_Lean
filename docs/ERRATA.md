# Errata recorded during the formalization

Source: H. Guo, *Ogus's conjecture on F-isocrystals*, [arXiv:2606.22637v1](https://arxiv.org/abs/2606.22637v1).
Numbers in parentheses are line numbers of the file `Ogus.tex` in the arXiv v1 source.

Formalizing a proof checks every step, so it surfaces small mistakes in the printed text. This page records them.
**None of them changes the truth of Theorem 3.23.** For Theorem 3.29, E19 and E20 are gaps in the printed proof
for arbitrary prisms; the Lean statement therefore assumes that the Frobenius `φ_A` is finite (deviation V10 in
[`DEVIATIONS.md`](DEVIATIONS.md)), under which the proof is repaired and fully checked.

Status: **confirmed** means that an independent check agreed (with an argument, a counterexample or a repair);
**candidate** means found but not yet independently checked.

| # | Where | Printed claim | Problem | Repair | Status |
|---|---|---|---|---|---|
| E1 | Lem 3.4, (i)⇒(ii) (1445–1484) | Koszul complex `Kos_M(x,y)` discrete ⇒ `M` is x- and y-torsionfree and `M = M[1/x] ∩ M[1/y]` | false unless `x, y` lie in the Jacobson radical: `A = k[x,y]`, `M = A/(x, y−1)` has `Kos_M(x,y)` acyclic, but `M` is x-torsion | add the hypothesis that `A` is `(x,y)`-adically complete (true wherever the paper uses it). Not used by Thm 3.23 | confirmed |
| E2 | Lem 3.25, proof (1987–2013) | uses `A_{L_𝔭} ⊗_A A_{L_𝔭} ≅ A_{L_𝔭}` | false for completions (compare `ℤ_p ⊗_ℤ ℤ_p`) | route R1 in [`DEVIATIONS.md`](DEVIATIONS.md); the statement is true. The same issue affects comparing `φ_A^*M_𝔭` with `φ_{L_𝔭}^*M_𝔭` in the heights step | confirmed; repair R1 confirmed |
| E3 | Lem 3.24, proof (1969–1985) | "pass to an open subset … `M_et` finite free" | `M_et` lives only on `D(I)`, so this does not work near `V(I)` | route R2 | confirmed; repair R2 confirmed |
| E4 | Def 3.22 (1907) | `α_𝔭 : … ≅ M_{L_𝔭} ⊗ …` | typo | read `M_𝔭` | confirmed (typo) |
| E5 | Cor 2.18 (946–950) | `A ≅ (∏ A_{L_𝔭}/pⁿ) ∩ (A/pⁿ[1/I])` | the left side should be `A/pⁿA` for finite `n` | read `A/pⁿA` | confirmed |
| E6 | convention (509–510) | a ring map out of a δ-ring carries the induced δ-structure | false in general (`ℤ_p → 𝔽_p`: `δ(p) = 1 − p^{p−1} ↦ 1 ≠ δ(0)`) | say that a compatible δ-structure is given or constructed | confirmed |
| E7 | Lem 2.14, proof (864, 873–875) | applies Prop 2.7 | Prop 2.7 assumes the prism transversal, Lem 2.14 only regular | a local-parameter argument proves the full lemma; alternatively state Lem 2.14 for transversal prisms (enough for Thm 3.23) | confirmed |
| E8 | Lem 2.14, proof (874) | the Frobenius is "finite flat" | "finite" does not follow: there is a transversal regular prism over `W(𝔽_p)` whose Frobenius is not finite | delete "finite"; flatness suffices for Kunz's theorem | confirmed |
| E9 | Cor 2.18, proof (954–969, esp. 967) | `N/IN = ∏ Ā_{L_𝔭}/p` | false in general (`A = ℤ_p[[u,t]]`, `d = u − p`, `n = 1`) | use the natural map `N/IN → ∏ Ā_{L_𝔭}/p`, injective by (867); index by `Ass_Ā(Ā/p)` | confirmed |
| E10 | Lem 3.25, statement (1989–1995) | the intersection is "reflexive over `A`" | it is reflexive over `A/pⁿ` in the sense of Def 3.3(2), not over `A` | change the base ring to `A/pⁿ` | confirmed |
| E11 | Thm 3.23, proof (1955); Lem 3.25 (1990) | tensor with `A_𝔭` | must be the completed `A_{L_𝔭}` (an explicit series shows the difference) | read `A_{L_𝔭}` | confirmed |
| E12 | Def 3.3 (1440) | `Coh^{wφ}` / "weak Frobenius modules" twice | no notation for the subcategory of Frobenius modules used at (1921) | name it `Coh^φ_refl` | confirmed (typo) |
| E13 | Def 3.1 (1415, 1418) | footnote "of"; an extra `)` in the displayed containment | typos | "or"; drop the `)` | confirmed (typo) |
| E14 | Introduction (449) | `A_{L_𝔭}` is "the `p`-complete localization of `A` at `𝔭`" | Construction 2.15 (895–899) uses the `(p, I)`-adic completion of `A_𝔓`; the two differ | say "`(p,I)`-adic completion of `A_𝔓`" | candidate |
| E15 | Lem 3.24, proof (1977) | basis `x_1, …, x_n` | `n` already denotes the level | call the basis length `r` | candidate (typo) |
| E16 | Lem 3.25, proof (1998–2000) | `M_et ∩ M_𝔭'` componentwise | the individual maps `M_et → M_𝔭'[1/I]` can have kernels (a product of prisms gives an example) | read each `M_et ∩ M_𝔭'` as an inverse image in `M_et` | candidate |
| E17 | Lem 3.25, proof (2002) | `I·A/(p^nA` | unclosed parenthesis; the argument needs `I` to generate the unit ideal on the overlap | `I·(A/pⁿA)`; say "generates the unit ideal" | candidate (typo) |
| E18 | Thm 3.23, proof (1964–1965) | "`M` is contained in `M[1/I]`" | the equality of two maps into `N` is detected by `N ⊆ N[1/I]`, not by `M ⊆ M[1/I]` | change to `N ⊆ N[1/I]` | candidate (typo) |
| E19 | Thm 3.29, proof, Step 3 (2189–2196, 2202–2203) | passage between the global and the intrinsic Frobenius pullbacks at `n = ∞` | repeats the whole-lattice comparison of E2, and route R1 covers only finite `n`; there is an explicit mod-`p` obstruction when `φ` is not finite | repaired when `φ_A` is finite (limits of the finite-level integral maps) or `A` is local (finite-length stabilization); the Lean statement assumes `φ_A` finite (V10) | confirmed |
| E20 | Thm 3.29, proof, Step 5 (2228, 2232) | "`M/pM` is equal to `⋂_{n>0} Im(M_n → M_1)`" by `M = lim M_n` | only `⊆` follows; `=` needs a Mittag-Leffler-type lifting (a tower of modules gives a counterexample to the general step; equivalently `K[p] = 0` for `K = ker(H → lim H/pⁿH)`) | minimal lattices (Du–Liu–Moon–Shimizu, Lem. 4.25): the intersections `K_k` of all full height-`[a,b]` sublattices satisfy `K_k ⊆ q(K_{k+1})`, which gives compatible lifts; needs `φ_A` finite, or `A` local. The Lean proof uses this repair (V10) | confirmed by two independent checks |
| E21 | Lem 3.26 (2027 vs 2034) | annihilator exponent from the bound `r` on the number of blocks | the exponent must keep the factor `s` (`d^{s·r}`): in a rank-one example the printed exponent is 2, the least working one 5 | keep the factor `s`; the lemma and its use survive. The Lean lemma (`coker_torsion_of_height`) asserts a uniform exponent `∃ r`, so it is unaffected | confirmed |

Summary: 21 entries. E1–E13 and E19–E21 are confirmed; E14–E18 are candidates. Six are typos (E4, E12, E13, E15,
E17, E18). E1 concerns Lemma 3.4; the printed proof of Theorem 3.29 cites that lemma, but the Lean proofs do not use it.
