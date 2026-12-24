import PrimitivePurity.Proofs.Completion.Reduction
import PrimitivePurity.Proofs.Prism.Intersection

/-!
# Finite reductions of the chart maps and Frobenius

The right edge of the diagram at Ogus.tex lines 929–941 is
injective after completion because its finite reductions are jointly injective.
-/

noncomputable section

namespace PrimitivePurity.OrientedTransversalRegularPrism

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] (P : OrientedTransversalRegularPrism p A)

abbrev reduceEt (n : ℕ) : P.AEt →+* Localization.Away (P.dModP n) :=
  CompletedAway.reduce p P.d n

abbrev reduceLocEt (n : ℕ) (q : P.Ass) : P.ALocEt q →+* TInvD (P.dModP n) (P.ALocModP n) q :=
  CompletedAway.reduce p (algebraMap A (P.ALoc q) P.d) n

abbrev quotAEtEquiv (n : ℕ) :
    P.AEt ⧸ Ideal.span {(p : P.AEt) ^ n} ≃+* Localization.Away (P.dModP n) :=
  CompletedAway.quotEquiv p P.d n

abbrev quotALocEtEquiv (n : ℕ) (q : P.Ass) :
    P.ALocEt q ⧸ Ideal.span {(p : P.ALocEt q) ^ n} ≃+* TInvD (P.dModP n) (P.ALocModP n) q :=
  CompletedAway.quotEquiv p (algebraMap A (P.ALoc q) P.d) n

@[simp] theorem quotAEtEquiv_mk (n : ℕ) (x : P.AEt) :
    P.quotAEtEquiv n (Ideal.Quotient.mk _ x) = P.reduceEt n x := rfl

@[simp] theorem quotALocEtEquiv_mk (n : ℕ) (q : P.Ass) (x : P.ALocEt q) :
    P.quotALocEtEquiv n q (Ideal.Quotient.mk _ x) = P.reduceLocEt n q x := rfl

theorem reduceEt_algebraMap (n : ℕ) (a : A) :
    P.reduceEt n (algebraMap A _ a) = toLoc (P.dModP n) (Ideal.Quotient.mk _ a) :=
  CompletedAway.reduce_algebraMap p P.d n a

theorem reduceLocEt_locToLocEt (n : ℕ) (q : P.Ass) (a : P.ALoc q) :
    P.reduceLocEt n q (P.locToLocEt q a) = locMap (P.dModP n) (P.ALocModP n) q
      (Ideal.Quotient.mk _ a) :=
  CompletedAway.reduce_algebraMap p _ n a

private lemma pow_zero_in_away_quot {R : Type*} [CommRing R] (t n : ℕ)
    (d : R ⧸ Ideal.span {(t : R) ^ n}) : (t : Localization.Away d) ^ n = 0 := by
  have h := congrArg (toLoc d)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ((t : R) ^ n)))
  simpa only [map_pow, map_natCast, map_zero] using h

theorem reduceLocEt_comp_etToLocEt (n : ℕ) (q : P.Ass) :
    (P.reduceLocEt n q).comp (P.etToLocEt q) =
      (etMap (P.dModP n) (P.ALocModP n) q).comp (P.reduceEt n) := by
  apply CompletedAway.hom_ext p P.d n (pow_zero_in_away_quot p n _)
  intro a
  simp only [RingHom.comp_apply, P.reduceEt_algebraMap]
  rw [show P.etToLocEt q (algebraMap A P.AEt a) = _ from
    RingHom.congr_fun (P.etToLocEt_comp_algebraMap q) a]
  change P.reduceLocEt n q (P.locToLocEt q _) = _
  rw [P.reduceLocEt_locToLocEt]
  exact (RingHom.congr_fun (etMap_comp_algebraMap (P.dModP n) (P.ALocModP n) q)
    (Ideal.Quotient.mk _ a)).symm

theorem reduceEt_comp_φEt (n : ℕ) :
    (P.reduceEt n).comp P.φEt = (P.φModPLoc n).comp (P.reduceEt n) := by
  apply CompletedAway.hom_ext p P.d n (pow_zero_in_away_quot p n _)
  intro a
  simp only [RingHom.comp_apply, P.reduceEt_algebraMap]
  rw [show P.φEt (algebraMap A _ a) = algebraMap A _ (P.φ a) from
    (RingHom.congr_fun P.algebraMap_comp_φEt a).symm, P.reduceEt_algebraMap]
  exact RingHom.congr_fun (P.frobData n).toLoc_comp (Ideal.Quotient.mk _ a)

theorem reduceLocEt_comp_φLocEt (n : ℕ) (q : P.Ass) :
    (P.reduceLocEt n q).comp (P.φLocEt q) = ((P.frobData n).φTet q).comp (P.reduceLocEt n q) := by
  apply CompletedAway.hom_ext p (algebraMap A (P.ALoc q) P.d) n (pow_zero_in_away_quot p n _)
  intro a
  change P.reduceLocEt n q (P.φLocEt q (P.locToLocEt q a)) =
    (P.frobData n).φTet q (P.reduceLocEt n q (P.locToLocEt q a))
  rw [show P.φLocEt q (P.locToLocEt q a) = P.locToLocEt q (P.φALoc q a) from
    (RingHom.congr_fun (P.locToLocEt_comp_φALoc q) a).symm,
    P.reduceLocEt_locToLocEt, P.reduceLocEt_locToLocEt]
  exact RingHom.congr_fun ((P.frobData n).locMap_comp q) (Ideal.Quotient.mk _ a)

/-- After inverting the orientation, all the finite local chart maps together
still detect zero. -/
theorem etMap_pi_injective (n : ℕ) :
    Function.Injective (RingHom.pi (etMap (P.dModP n) (P.ALocModP n))) := by
  let d := P.dModP n
  let T := P.ALocModP n
  apply (RingHom.injective_iff_ker_eq_bot (RingHom.pi (etMap d T))).mpr
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  change RingHom.pi (etMap d T) x = 0 at hx
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj d x
  have haz : a = 0 := by
    apply P.modPMap_injective n
    funext q
    change P.modPMap n q a = P.modPMap n q 0
    have hq : etMap d T q x = 0 := congrFun hx q
    have h := congrArg (etMap d T q) ha
    change etMap d T q (x * (toLoc d d) ^ k) = etMap d T q (toLoc d a) at h
    rw [map_mul, hq, zero_mul, show etMap d T q (toLoc d a) = _ from
      RingHom.congr_fun (etMap_comp_algebraMap d T q) a] at h
    have hz : locMap d T q (P.modPMap n q a) = locMap d T q (P.modPMap n q 0) := by
      rw [map_zero, map_zero]
      exact h.symm
    obtain ⟨j, hj⟩ := IsLocalization.Away.exists_of_eq (P.modPMap n q d) hz
    exact IsLeftRegular.pow j (P.isSMulRegular_d_ALocModP n q) hj
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away d) d k).mul_right_cancel
  simpa only [haz, map_zero, zero_mul] using ha

/-- The completed map from the étale chart to the product of local overlaps
is injective. -/
theorem etToLocEt_pi_injective : Function.Injective (RingHom.pi P.etToLocEt) := by
  intro x y h
  apply CompletedAway.ext_reduce p P.d
  intro n
  apply P.etMap_pi_injective n
  funext q
  have he (z : P.AEt) := RingHom.congr_fun (P.reduceLocEt_comp_etToLocEt n q) z
  exact (he x).symm.trans ((congrArg (P.reduceLocEt n q) (congrFun h q)).trans (he y))

end PrimitivePurity.OrientedTransversalRegularPrism
