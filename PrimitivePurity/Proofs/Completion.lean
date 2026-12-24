import PrimitivePurity.Proofs.Completion.Basic
import PrimitivePurity.Proofs.Completion.Maps
import PrimitivePurity.Proofs.Completion.FlatCriterion
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Completed chart API for Theorem 3.29

Flatness of the map between the two completed charts follows from the flat
finite reductions of this same map (Ogus.tex lines 929–941 and
2159–2176).
-/

noncomputable section

namespace PrimitivePurity.OrientedTransversalRegularPrism

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] (P : OrientedTransversalRegularPrism p A)

theorem quotAEtEquiv_comp_algebraMap (n : ℕ) :
    (P.quotAEtEquiv n).toRingHom.comp (CompletedAway.mapModPow (algebraMap A P.AEt) p n) =
      toLoc (P.dModP n) := by
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext (P.reduceEt_algebraMap n)

theorem quotALocEtEquiv_comp_locToLocEt (n : ℕ) (q : P.Ass) :
    (P.quotALocEtEquiv n q).toRingHom.comp (CompletedAway.mapModPow (P.locToLocEt q) p n) =
      locMap (P.dModP n) (P.ALocModP n) q := by
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext (P.reduceLocEt_locToLocEt n q)

theorem quotALocEtEquiv_comp_etToLocEt (n : ℕ) (q : P.Ass) :
    (P.quotALocEtEquiv n q).toRingHom.comp (CompletedAway.mapModPow (P.etToLocEt q) p n) =
      (etMap (P.dModP n) (P.ALocModP n) q).comp (P.quotAEtEquiv n).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun x => RingHom.congr_fun (P.reduceLocEt_comp_etToLocEt n q) x

theorem quotAEtEquiv_comp_φEt (n : ℕ) :
    (P.quotAEtEquiv n).toRingHom.comp (CompletedAway.mapModPow P.φEt p n) =
      (P.φModPLoc n).comp (P.quotAEtEquiv n).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun x => RingHom.congr_fun (P.reduceEt_comp_φEt n) x

theorem quotALocEtEquiv_comp_φLocEt (n : ℕ) (q : P.Ass) :
    (P.quotALocEtEquiv n q).toRingHom.comp (CompletedAway.mapModPow (P.φLocEt q) p n) =
      ((P.frobData n).φTet q).comp (P.quotALocEtEquiv n q).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun x => RingHom.congr_fun (P.reduceLocEt_comp_φLocEt n q) x

private lemma flat_quotientMap_of_map_eq {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (J : Ideal R) (K : Ideal S) (h : J.map f = K)
    (hle : J ≤ K.comap f) : (Ideal.quotientMap K f hle).Flat := by
  subst K
  let := f.toAlgebra
  have : Module.Flat R S := hf
  exact RingHom.flat_algebraMap_iff.mpr <| Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S J).toLinearEquiv

theorem etMap_flat (n : ℕ) (q : P.Ass) : (etMap (P.dModP n) (P.ALocModP n) q).Flat := by
  let := P.regular
  have hf : (algebraMap A (P.ALoc q)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans A (Localization.AtPrime (q : Ideal A)) _)
  have hn : (P.modPMap n q).Flat :=
    flat_quotientMap_of_map_eq _ hf _ _ (by
      rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]) _
  exact RingHom.Flat.isStableUnderBaseChange.localizationPreserves.away
    (P.modPMap n q) (P.dModP n) _ _ hn

/-- The canonical map from the global completed chart to each completed local
overlap is flat. -/
theorem etToLocEt_flat (q : P.Ass) : (P.etToLocEt q).Flat := by
  let := P.isNoetherianRing_away
  let := P.isNoetherianRing_ALocAway q
  have : IsNoetherianRing P.AEt := isNoetherianRing_completion _
  have : IsNoetherianRing (P.ALocEt q) := isNoetherianRing_completion _
  let := P.isAdicComplete_ALocEt q
  apply CompletedAway.flat_of_flat_modPow _ p (IsAdicComplete.le_jacobson _) (P.isSMulRegular_p_ALocEt q)
  intro n _
  let e := P.quotAEtEquiv n
  let e' := P.quotALocEtEquiv n q
  let g := etMap (P.dModP n) (P.ALocModP n) q
  have he : CompletedAway.mapModPow (P.etToLocEt q) p n =
      e'.symm.toRingHom.comp (g.comp e.toRingHom) := by
    apply RingHom.ext
    intro x
    apply e'.injective
    exact (RingHom.congr_fun (P.quotALocEtEquiv_comp_etToLocEt n q) x).trans
      (e'.apply_symm_apply _).symm
  rw [he]
  exact ((RingHom.Flat.of_bijective e.bijective).comp (P.etMap_flat n q)).comp
    (RingHom.Flat.of_bijective e'.symm.bijective)

end PrimitivePurity.OrientedTransversalRegularPrism
