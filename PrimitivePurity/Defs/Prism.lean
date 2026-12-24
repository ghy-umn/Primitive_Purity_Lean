import PrimitivePurity.Defs.BaseChangeFrob
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Oriented transversal regular prisms and their complete localizations

Sources (arXiv:2606.22637v1, `Ogus.tex`):
* regular prism: Definition 2.6(i) (`def:regular_prism`, lines 635–650); transversal prism:
  [BS22]; prisms are `δ`-pairs `(A, I)` with `I` an invertible ideal, `A` (derived)
  `(p, I)`-complete, and `p ∈ I + φ(I)A` [BS22, Def. 3.2, Lemma 2.24];
* `A_{L_𝔭}`: Construction 2.15 (`const:localization_of_regular_prism`, lines 887–901): the
  `(p, I)`-completion of `A_𝔓`, for `𝔓 ∈ Ass_A(Ā/pĀ)`; its `δ`-structure is the unique one
  compatible with `A` (Prop. 2.16(ii), [BS22, Lemma 2.18]).

Scope (deviations, see `docs/DEVIATIONS.md`):
* V1: `I = (d)` principal with a chosen generator `d` (decided by the author);
* V2: the prism need not lie over `W(k)` (the source's standing convention, line 506; decided by
  the author);
* `A` is `p`-torsionfree here (it is regular and transversal), so a `δ`-structure is the same as
  a Frobenius lift `φ` (`δ(x) = (φ(x) - xᵖ)/p`, [BS22, Rmk. 2.2]); for noetherian `A`, derived
  `(p, d)`-completeness is classical `(p, d)`-adic completeness.

The Frobenius endomorphisms of `A/pⁿ`, `A_{L_𝔭}/pⁿ` and their localizations at `d` are the ones
induced by `φ_A`; they are assembled into `frobData`.
-/

open CategoryTheory

namespace PrimitivePurity

universe u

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

namespace OrientedTransversalRegularPrism

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
  (P : OrientedTransversalRegularPrism p A)

/-! ### `A_{L_𝔭}` and its Frobenius -/

/-- The index set `Ass_A(Ā/pĀ)`, with `Ā/pĀ = A/(p, d)`; it is in canonical bijection with
`Ass_{Ā}(Ā/pĀ)` (Construction 2.15(2), Stacks 05DZ) — deviation V4. -/
abbrev Ass : Type u := associatedPrimes A (A ⧸ Ideal.span {(p : A), P.d})

/-- The ideal `(p, d)` of `A_𝔓`. -/
abbrev locIdeal (𝔓 : P.Ass) : Ideal (Localization.AtPrime (𝔓 : Ideal A)) :=
  Ideal.span {(p : Localization.AtPrime (𝔓 : Ideal A)),
    algebraMap A (Localization.AtPrime (𝔓 : Ideal A)) P.d}

/-- `A_{L_𝔭}`: the `(p, d)`-adic completion of `A_𝔓` (Construction 2.15(2)). -/
abbrev ALoc (𝔓 : P.Ass) : Type u :=
  AdicCompletion (P.locIdeal 𝔓) (Localization.AtPrime (𝔓 : Ideal A))

lemma span_le_ass (𝔓 : P.Ass) : Ideal.span {(p : A), P.d} ≤ (𝔓 : Ideal A) := by
  refine le_trans ?_ (IsAssociatedPrime.annihilator_le 𝔓.2)
  intro x hx
  rw [Submodule.mem_annihilator]
  intro m _
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ hx

lemma comap_φ (𝔓 : P.Ass) : (𝔓 : Ideal A) = Ideal.comap P.φ (𝔓 : Ideal A) := by
  have hp : (p : A) ∈ (𝔓 : Ideal A) :=
    P.span_le_ass 𝔓 (Ideal.subset_span (by simp))
  ext x
  rw [Ideal.mem_comap]
  obtain ⟨c, hc⟩ := P.frobenius_lift x
  have hφ : P.φ x = x ^ p + p * c := by rw [← hc]; ring
  rw [hφ]
  constructor
  · intro hx
    exact Ideal.add_mem _ (Ideal.pow_mem_of_mem _ hx _ (Fact.out : p.Prime).pos)
      (Ideal.mul_mem_right _ _ hp)
  · intro hx
    have : x ^ p ∈ (𝔓 : Ideal A) := by
      have := Ideal.sub_mem _ hx (Ideal.mul_mem_right c _ hp)
      simpa using this
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ this

/-- The Frobenius of `A_𝔓`. -/
noncomputable def φLocal (𝔓 : P.Ass) :
    Localization.AtPrime (𝔓 : Ideal A) →+* Localization.AtPrime (𝔓 : Ideal A) :=
  Localization.localRingHom _ _ P.φ (P.comap_φ 𝔓)

lemma locIdeal_le_comap (𝔓 : P.Ass) :
    P.locIdeal 𝔓 ≤ (P.locIdeal 𝔓).comap (P.φLocal 𝔓) := by
  rw [Ideal.span_le]
  rintro x (rfl | rfl)
  · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.subset_span (by simp)
  · rw [SetLike.mem_coe, Ideal.mem_comap, φLocal, Localization.localRingHom_to_map]
    obtain ⟨c, hc⟩ := P.frobenius_lift P.d
    have hφ : P.φ P.d = P.d ^ p + p * c := by rw [← hc]; ring
    rw [hφ, map_add, map_pow, map_mul, map_natCast]
    refine Ideal.add_mem _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) _
      (Fact.out : p.Prime).pos) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

lemma pow_le_comap (𝔓 : P.Ass) (n : ℕ) :
    P.locIdeal 𝔓 ^ n ≤ (P.locIdeal 𝔓 ^ n).comap (P.φLocal 𝔓) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (P.locIdeal_le_comap 𝔓)) n

/-- For an adic Cauchy sequence, the classes of its terms are compatible. -/
lemma factorPow_comp_evalₐ {R : Type u} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow I hle).comp (AdicCompletion.evalₐ I n : AdicCompletion I R →+* _) =
      (AdicCompletion.evalₐ I m : AdicCompletion I R →+* _) := by
  ext x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AdicCompletion.evalₐ_mk,
    Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  rw [eq_comm, Ideal.Quotient.eq]
  have h := s.2 hle
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  simpa using h

/-- The maps `A_{L_𝔭} → A_𝔓/(p, d)ⁿ → A_𝔓/(p, d)ⁿ` induced by `φ_{A_𝔓}` are compatible. -/
lemma φALoc_compat (𝔓 : P.Ass) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (P.locIdeal 𝔓) hle).comp
        ((Ideal.quotientMap (P.locIdeal 𝔓 ^ n) (P.φLocal 𝔓) (P.pow_le_comap 𝔓 n)).comp
          (AdicCompletion.evalₐ (P.locIdeal 𝔓) n : P.ALoc 𝔓 →+* _)) =
      (Ideal.quotientMap (P.locIdeal 𝔓 ^ m) (P.φLocal 𝔓) (P.pow_le_comap 𝔓 m)).comp
        (AdicCompletion.evalₐ (P.locIdeal 𝔓) m : P.ALoc 𝔓 →+* _) := by
  rw [← factorPow_comp_evalₐ (P.locIdeal 𝔓) hle, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  congr 1
  ext x
  simp [Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]

/-- The Frobenius of `A_{L_𝔭}`: the extension of `φ_{A_𝔓}` to the `(p, d)`-adic completion. It is the
unique ring endomorphism compatible with `φ_A` and a Frobenius lift on all of `A_{L_𝔭}`
(`CompletedFrobenius.lean`), i.e. the `δ`-structure of Prop. 2.16(ii) (deviation V9). -/
noncomputable def φALoc (𝔓 : P.Ass) : P.ALoc 𝔓 →+* P.ALoc 𝔓 :=
  AdicCompletion.liftRingHom (P.locIdeal 𝔓)
    (fun n => (Ideal.quotientMap (P.locIdeal 𝔓 ^ n) (P.φLocal 𝔓) (P.pow_le_comap 𝔓 n)).comp
      (AdicCompletion.evalₐ (P.locIdeal 𝔓) n : P.ALoc 𝔓 →+* _))
    (fun hle => P.φALoc_compat 𝔓 hle)

lemma φALoc_algebraMap (𝔓 : P.Ass) (a : A) :
    P.φALoc 𝔓 (algebraMap A (P.ALoc 𝔓) a) = algebraMap A (P.ALoc 𝔓) (P.φ a) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [φALoc, AdicCompletion.evalₐ_liftRingHom _ _ (fun hle => P.φALoc_compat 𝔓 hle),
    RingHom.comp_apply, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply]
  simp only [RingHom.coe_coe, AdicCompletion.evalₐ_of, Ideal.quotientMap_mk, φLocal,
    Localization.localRingHom_to_map]

/-! ### Reductions mod `pⁿ` -/

/-- `A/pⁿA`. -/
@[nolint unusedArguments]
abbrev ModP (_P : OrientedTransversalRegularPrism p A) (n : ℕ) : Type u :=
  A ⧸ Ideal.span {(p : A) ^ n}

/-- The image of `d` in `A/pⁿA`. -/
abbrev dModP (n : ℕ) : P.ModP n := Ideal.Quotient.mk _ P.d

/-- `A_{L_𝔭}/pⁿ`. -/
abbrev ALocModP (n : ℕ) (𝔓 : P.Ass) : Type u :=
  P.ALoc 𝔓 ⧸ Ideal.span {(p : P.ALoc 𝔓) ^ n}

/-- The canonical map `A/pⁿ → A_{L_𝔭}/pⁿ`. -/
noncomputable def modPMap (n : ℕ) (𝔓 : P.Ass) : P.ModP n →+* P.ALocModP n 𝔓 :=
  Ideal.quotientMap _ (algebraMap A (P.ALoc 𝔓)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      map_natCast]
    exact Ideal.mem_span_singleton_self _)

noncomputable instance (n : ℕ) (𝔓 : P.Ass) : Algebra (P.ModP n) (P.ALocModP n 𝔓) :=
  (P.modPMap n 𝔓).toAlgebra

/-- The Frobenius of `A/pⁿ`. -/
noncomputable def φModP (n : ℕ) : P.ModP n →+* P.ModP n :=
  Ideal.quotientMap _ P.φ (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      map_natCast]
    exact Ideal.mem_span_singleton_self _)

/-- The Frobenius of `A_{L_𝔭}/pⁿ`. -/
noncomputable def φALocModP (n : ℕ) (𝔓 : P.Ass) : P.ALocModP n 𝔓 →+* P.ALocModP n 𝔓 :=
  Ideal.quotientMap _ (P.φALoc 𝔓) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      map_natCast]
    exact Ideal.mem_span_singleton_self _)

lemma algebraMap_comp_φModP (n : ℕ) (𝔓 : P.Ass) :
    (algebraMap (P.ModP n) (P.ALocModP n 𝔓)).comp (P.φModP n) =
      (P.φALocModP n 𝔓).comp (algebraMap (P.ModP n) (P.ALocModP n 𝔓)) := by
  apply Ideal.Quotient.ringHom_ext
  ext a
  simp [RingHom.algebraMap_toAlgebra, modPMap, φModP, φALocModP, Ideal.quotientMap_mk,
    φALoc_algebraMap]

/-- If `g : A → S` kills `pⁿ` and `g d` is a unit, then `g (φ d)` is a unit:
`φ(d) = dᵖ + p c` and `g p` is nilpotent. -/
lemma isUnit_φ_d {S : Type u} [CommRing S] (g : A →+* S) (n : ℕ) (hn : g ((p : A) ^ n) = 0)
    (hd : IsUnit (g P.d)) : IsUnit (g (P.φ P.d)) := by
  obtain ⟨c, hc⟩ := P.frobenius_lift P.d
  have hφ : P.φ P.d = P.d ^ p + p * c := by rw [← hc]; ring
  rw [hφ, map_add, map_pow, map_mul]
  refine IsNilpotent.isUnit_add_left_of_commute ?_ (hd.pow p) (Commute.all _ _)
  exact (Commute.all _ _).isNilpotent_mul_right ⟨n, by rw [← map_pow, hn]⟩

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

end OrientedTransversalRegularPrism

end PrimitivePurity
