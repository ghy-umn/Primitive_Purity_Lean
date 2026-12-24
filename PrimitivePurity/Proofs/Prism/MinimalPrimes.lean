import PrimitivePurity.Defs.Prism
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import StacksFrontier.RingTheory.CohenMacaulay.Dimension
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# The minimal primes of the transversal special fiber

For Lemma 2.14 and Construction 2.15 (Ogus.tex, lines 862–901),
use the weakly regular sequence `[d, p]`. At an associated prime the ambient
local ring is regular, and quotienting by the sequence preserves Cohen–Macaulayness.
-/

universe u

namespace PrimitivePurity.OrientedTransversalRegularPrism

open RingTheory.Sequence IsLocalRing
open scoped Pointwise

/-- Quotient by a weakly regular sequence in the maximal ideal preserves
the equality of depth and support dimension. -/
private lemma depth_eq_supportDim_quotient_ofList {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (rs : List R) {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hcm : (Module.depth R (maximalIdeal R) M : WithBot ℕ∞) = Module.supportDim R M)
    (hreg : IsWeaklyRegular M rs) (hmem : ∀ x ∈ rs, x ∈ maximalIdeal R) :
    (Module.depth R (maximalIdeal R) (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) : WithBot ℕ∞) =
      Module.supportDim R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) := by
  induction rs generalizing M with
  | nil =>
    let e := Submodule.quotEquivOfEqBot (Ideal.ofList ([] : List R) • (⊤ : Submodule R M))
      (by simp)
    rwa [Module.depth_eq_depth_of_linearEquiv _ e, Module.supportDim_eq_of_equiv e]
  | cons x rs ih =>
    obtain ⟨hx, hrs⟩ := (isWeaklyRegular_cons_iff M x rs).mp hreg
    let e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs
    rw [Module.depth_eq_depth_of_linearEquiv _ e, Module.supportDim_eq_of_equiv e]
    exact ih ((Module.depth_eq_supportDim_iff_quotSMulTop (hmem x (List.mem_cons_self ..)) hx).mp hcm)
      hrs (fun y hy => hmem y (List.mem_cons_of_mem x hy))

/-- Over a regular ring the quotient by a weakly regular sequence has no embedded primes. -/
private lemma minimalPrimes_eq_associatedPrimes_ofList {R : Type*} [CommRing R] [IsRegularRing R]
    (rs : List R) (hreg : IsWeaklyRegular R rs) :
    (Ideal.ofList rs).minimalPrimes = associatedPrimes R (R ⧸ Ideal.ofList rs) := by
  let I := Ideal.ofList rs
  apply Set.Subset.antisymm
  · simpa only [Ideal.annihilator_quotient] using
      Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ I)
  intro q hq
  have : q.IsPrime := IsAssociatedPrime.isPrime hq
  let S := Localization.AtPrime q
  let f := algebraMap R S
  have hunder : (maximalIdeal S).under R = q := Localization.AtPrime.under_maximalIdeal
  have hIq : I ≤ q := by
    simpa only [Submodule.annihilator_top, Ideal.annihilator_quotient] using
      (IsAssociatedPrime.annihilator_le hq)
  have hmem : ∀ y ∈ rs.map f, y ∈ maximalIdeal S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S q x).mpr (hIq (Ideal.subset_span hx))
  have hregS : IsWeaklyRegular S (rs.map f) := hreg.of_isLocalization S q.primeCompl
  have hcmS : (Module.depth S (maximalIdeal S) S : WithBot ℕ∞) = Module.supportDim S S := by
    rw [Module.supportDim_self_eq_ringKrullDim]
    exact (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay S).2
  have hcm := depth_eq_supportDim_quotient_ofList (rs.map f) hcmS hregS hmem
  have hideal : Ideal.ofList (rs.map f) • (⊤ : Submodule S S) = I.map f := by
    rw [← Ideal.map_ofList]
    exact Ideal.mul_top _
  rw [hideal] at hcm
  have hass : maximalIdeal S ∈ associatedPrimes S (S ⧸ I.map f) := by
    let e := Submodule.quotEquivOfEq _ _ (Ideal.localized'_eq_map S q.primeCompl I)
    apply (LinearEquiv.isAssociatedPrime_iff e).mp
    apply Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      q.primeCompl (I.toLocalizedQuotient' S q.primeCompl (Algebra.linearMap R S))
    simpa only [← Ideal.under_def, hunder] using hq
  let m : PrimeSpectrum S := ⟨maximalIdeal S, inferInstance⟩
  have hmin := (Module.ringKrullDim_quotient_eq_supportDim_and_minimal_support_of_mem_associatedPrimes
    hcm (p := m) hass).2
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient] at hmin
  have hm : maximalIdeal S ∈ (I.map f).minimalPrimes := by
    refine ⟨⟨inferInstance, hmin.prop⟩, ?_⟩
    intro J hJ hle
    exact @hmin.2 ⟨J, hJ.1⟩ hJ.2 hle
  rw [IsLocalization.minimalPrimes_map q.primeCompl S I] at hm
  simpa only [Set.mem_preimage, hunder] using hm

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)

theorem ass_finite : (associatedPrimes A (A ⧸ Ideal.span {(p : A), P.d})).Finite := by
  have := P.regular
  exact associatedPrimes.finite A _

theorem minimalPrimes_eq_ass :
    (Ideal.span {(p : A), P.d}).minimalPrimes = associatedPrimes A (A ⧸ Ideal.span {(p : A), P.d}) := by
  have := P.regular
  have hreg : IsWeaklyRegular A [P.d, (p : A)] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    refine ⟨P.d_regular, ?_⟩
    have he : P.d • (⊤ : Submodule A A) = Ideal.span {P.d} := by
      rw [← Submodule.ideal_span_singleton_smul]
      exact Ideal.mul_top _
    let e := Submodule.quotEquivOfEq _ _ he
    apply (e.isSMulRegular_congr (p : A)).mpr
    exact P.transversal
  have hI : Ideal.ofList [P.d, (p : A)] = Ideal.span {(p : A), P.d} := by
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, sup_comm, Ideal.span_insert]
  exact hI ▸ minimalPrimes_eq_associatedPrimes_ofList _ hreg

theorem mem_minimalPrimes_dModP_iff {n : ℕ} (hn : n ≠ 0) (Q : Ideal (P.ModP n)) :
    Q ∈ (Ideal.span {P.dModP n}).minimalPrimes ↔
      Q.comap (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n})) ∈
        associatedPrimes A (A ⧸ Ideal.span {(p : A), P.d}) := by
  let f := Ideal.Quotient.mk (Ideal.span {(p : A) ^ n})
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hrad : ((Ideal.span {P.dModP n}).comap f).radical = (Ideal.span {(p : A), P.d}).radical := by
    have hmap : (Ideal.span {P.d}).map f = Ideal.span {P.dModP n} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← hmap, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, Ideal.span_insert, sup_comm (Ideal.span {P.d}),
      ← Ideal.span_singleton_pow, Ideal.radical_sup, Ideal.radical_pow _ hn, ← Ideal.radical_sup]
  have hmin := congrArg Ideal.minimalPrimes hrad
  simp only [Ideal.radical_minimalPrimes] at hmin
  rw [← P.minimalPrimes_eq_ass, ← hmin, Ideal.comap_minimalPrimes_eq_of_surjective hf]
  exact ((Ideal.comap_injective_of_surjective f hf).mem_set_image).symm

end PrimitivePurity.OrientedTransversalRegularPrism
