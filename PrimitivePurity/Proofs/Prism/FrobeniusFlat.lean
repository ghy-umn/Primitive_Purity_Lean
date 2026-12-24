import PrimitivePurity.Defs.Prism
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.Flat.MiracleFlatness
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# Flatness of the Frobenius lift

Finite-level form of Proposition 2.7 (Ogus.tex, lines 652–680).
At each maximal ideal the lift induces a local endomorphism with zero-dimensional
closed fibre. Miracle flatness gives flatness there, and base change gives each reduction.
-/

universe u

namespace PrimitivePurity.OrientedTransversalRegularPrism

open IsLocalRing

private theorem flat_of_localizations {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h : ∀ (m : Ideal S) [m.IsMaximal], ((algebraMap S (Localization.AtPrime m)).comp f).Flat) :
    f.Flat := by
  algebraize_only [f]
  rw [RingHom.Flat]
  apply Module.flat_of_isLocalized_maximal S S (fun m ↦ Localization.AtPrime m)
    (fun m ↦ Algebra.linearMap S _)
  intro m _
  exact (RingHom.flat_algebraMap_iff.mp (by
    rw [IsScalarTower.algebraMap_eq R S (Localization.AtPrime m)]
    exact h m))

private theorem flat_of_regular_local_endomorphism {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (f : R →+* R) [IsLocalHom f]
    (hrad : ((maximalIdeal R).map f).radical = maximalIdeal R) : f.Flat := by
  have hdim : ringKrullDim (R ⧸ (maximalIdeal R).map f) = 0 := by
    rw [ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical, hrad, ← ringKrullDim_quotient]
    exact ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)
  have hCM :=
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).2
  let := f.toAlgebra
  exact Module.Flat.of_isMaximalCohenMacaulay_of_ringKrullDim_eq_add hCM (by
    change ringKrullDim R = ringKrullDim R + ringKrullDim (R ⧸ (maximalIdeal R).map f)
    rw [hdim, add_zero])

private theorem flat_quotient_of_map_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.Flat) (I : Ideal R) (J : Ideal S) (hIJ : I.map f = J) :
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hIJ.le)).Flat := by
  subst J
  let := f.toAlgebra
  have : Module.Flat R S := hf
  exact RingHom.flat_algebraMap_iff.mpr <| Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)

private theorem φ_flat : P.φ.Flat := by
  let := P.regular
  let := P.complete
  apply flat_of_localizations
  intro m hm
  have hp : (p : A) ∈ m :=
    Ring.jacobson_le_of_isMaximal m (IsAdicComplete.le_jacobson (Ideal.span {(p : A), P.d})
      (Ideal.subset_span (by simp)))
  have hcomap : m = m.comap P.φ := by
    ext x
    obtain ⟨c, hc⟩ := P.frobenius_lift x
    have heq : P.φ x = x ^ p + p * c := by rw [← hc]; ring
    rw [Ideal.mem_comap, heq, m.add_mem_iff_left (m.mul_mem_right c hp)]
    exact ⟨fun hx ↦ m.pow_mem_of_mem hx _ (Fact.out : p.Prime).pos,
      fun hx ↦ hm.isPrime.mem_of_pow_mem _ hx⟩
  let B := Localization.AtPrime m
  let g := algebraMap A B
  let F := Localization.localRingHom m m P.φ hcomap
  have hloc (x : A) : F (g x) = g (P.φ x) := Localization.localRingHom_to_map ..
  have hmB : m.map g = maximalIdeal B := Localization.AtPrime.map_eq_maximalIdeal
  let J := (maximalIdeal B).map F
  have himage (x : A) (hx : x ∈ m) : g (P.φ x) ∈ J := by
    rw [← hloc]
    exact Ideal.mem_map_of_mem _ (hmB ▸ Ideal.mem_map_of_mem g hx)
  have hpJ : g (p : A) ∈ J := by simpa only [map_natCast] using himage p hp
  have hrad : J.radical = maximalIdeal B := by
    apply le_antisymm
    · exact (maximalIdeal.isMaximal B).isPrime.radical_le_iff.mpr (map_maximalIdeal_le F)
    · rw [← hmB, Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨c, hc⟩ := P.frobenius_lift x
      have heq : x ^ p = P.φ x - p * c := by rw [← hc]; ring
      exact ⟨p, by rw [← map_pow, heq, map_sub, map_mul]
                   exact J.sub_mem (himage x hx) (J.mul_mem_right _ hpJ)⟩
  have hF := flat_of_regular_local_endomorphism F hrad
  have hcomp : g.comp P.φ = F.comp g := RingHom.ext fun x ↦ (hloc x).symm
  change (g.comp P.φ).Flat
  rw [hcomp]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B m.primeCompl)) hF

theorem φModP_flat (n : ℕ) : (P.φModP n).Flat := by
  apply flat_quotient_of_map_eq P.φ (φ_flat P)
  rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

end PrimitivePurity.OrientedTransversalRegularPrism
