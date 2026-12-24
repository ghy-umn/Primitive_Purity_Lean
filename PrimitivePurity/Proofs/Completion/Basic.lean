import PrimitivePurity.Infinite.Defs.Completion
import PrimitivePurity.Defs.CompletedFrobenius
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Regularity, completeness and flatness of the completed charts

The chart rings are defined in Construction 2.15 and Definition 3.22
(Ogus.tex lines 887–901 and 1897–1913).
-/

noncomputable section

namespace PrimitivePurity

open AdicCompletion MvPolynomial

/-- The power series presentation of a Noetherian completion (Stacks 0316).
The proof follows the presentation in the Stacks library file
`StacksFrontier/RingTheory/AdicCompletion/NoetherianRing/PowerSeriesSurjection.lean`, re-proved here with
`adicMap`. -/
theorem isNoetherianRing_completion {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  classical
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing I
  let g (i : (s : Set R)) := (i : R)
  let f := MvPolynomial.eval g
  let J := idealOfVars (s : Set R) R
  have hJ : J.FG := fg_idealOfVars _ _
  have hmap : J.map f = I := by
    rw [show J = Ideal.span (Set.range X) from rfl, Ideal.map_span, ← Set.range_comp]
    simpa [f, Function.comp_def, g] using hs
  have hf : J ≤ I.comap f := Ideal.map_le_iff_le_comap.mp hmap.le
  let Φ := adicMap J I f hf
  let K := J.map (algebraMap _ (AdicCompletion J (MvPolynomial (s : Set R) R)))
  have hK : K.map Φ = I.map (algebraMap R (AdicCompletion I R)) := by
    rw [show K = J.map _ from rfl, Ideal.map_map,
      show Φ.comp (algebraMap _ _) = (algebraMap R _).comp f from
        RingHom.ext (fun x => adicMap_algebraMap J I f hf x), ← Ideal.map_map, hmap]
  have : IsPrecomplete K (AdicCompletion J (MvPolynomial (s : Set R) R)) := (isAdicComplete_self J hJ).toIsPrecomplete
  have : IsHausdorff (K.map Φ) (AdicCompletion I R) := by
    rw [hK]
    exact (isAdicComplete_self I (Ideal.fg_of_isNoetherianRing I)).toIsHausdorff
  have surj : Function.Surjective Φ := by
    apply surjective_of_mk_map_comp_surjective (I := K)
    rw [hK]
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := I) (evalOneₐ I z)
    refine ⟨algebraMap _ _ (C (σ := (s : Set R)) r), ?_⟩
    rw [RingHom.comp_apply, show Φ _ = algebraMap R _ r by
      rw [show Φ _ = _ from adicMap_algebraMap J I f hf _, show f (C r) = r from eval_C _],
      Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← ker_evalOneₐ_eq_map I (Ideal.fg_of_isNoetherianRing I),
      RingHom.mem_ker, map_sub, sub_eq_zero]
    simpa using hr
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (s : Set R) R
  exact isNoetherianRing_of_surjective _ _ (Φ.comp e.toRingEquiv.toRingHom) (surj.comp e.surjective)

private lemma complete_at_natCast {R : Type*} [CommRing R] (p : ℕ) :
    let C := AdicCompletion (Ideal.span {(p : R)}) R
    IsAdicComplete (Ideal.span {(p : C)}) C := by
  simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using
    isAdicComplete_self (Ideal.span {(p : R)}) (Submodule.fg_span_singleton _)

namespace OrientedTransversalRegularPrism

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] (P : OrientedTransversalRegularPrism p A)

theorem isNoetherianRing_away : IsNoetherianRing (Localization.Away P.d) := by
  let := P.regular
  infer_instance

theorem isNoetherianRing_ALoc (q : P.Ass) : IsNoetherianRing (P.ALoc q) := by
  let := P.regular
  exact isNoetherianRing_completion _

theorem isNoetherianRing_ALocAway (q : P.Ass) :
    IsNoetherianRing (Localization.Away (algebraMap A (P.ALoc q) P.d)) := by
  let := P.isNoetherianRing_ALoc q
  infer_instance

theorem flat_AEt : Module.Flat A P.AEt := by
  let := P.isNoetherianRing_away
  exact Module.Flat.trans A (Localization.Away P.d) P.AEt

theorem flat_ALocEt (q : P.Ass) : Module.Flat (P.ALoc q) (P.ALocEt q) := by
  let := P.isNoetherianRing_ALocAway q
  exact Module.Flat.trans (P.ALoc q) (Localization.Away (algebraMap A (P.ALoc q) P.d)) (P.ALocEt q)

theorem isSMulRegular_p_AEt : IsSMulRegular P.AEt (p : P.AEt) := by
  let := P.flat_AEt
  simpa only [map_natCast] using P.p_regular.of_flat (S := P.AEt)

theorem isSMulRegular_p_ALocEt (q : P.Ass) : IsSMulRegular (P.ALocEt q) (p : P.ALocEt q) := by
  let := P.flat_ALocEt q
  simpa only [map_natCast] using (P.isSMulRegular_p_ALoc q).of_flat (S := P.ALocEt q)

theorem isAdicComplete_AEt : IsAdicComplete (Ideal.span {(p : P.AEt)}) P.AEt :=
  complete_at_natCast (R := Localization.Away P.d) p

theorem isAdicComplete_ALocEt (q : P.Ass) :
    IsAdicComplete (Ideal.span {(p : P.ALocEt q)}) (P.ALocEt q) :=
  complete_at_natCast (R := Localization.Away (algebraMap A (P.ALoc q) P.d)) p

end OrientedTransversalRegularPrism

end PrimitivePurity
