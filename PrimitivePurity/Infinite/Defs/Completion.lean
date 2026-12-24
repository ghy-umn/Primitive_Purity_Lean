import PrimitivePurity.Defs.Prism

/-!
# Completed étale rings at infinite level

The overlap in Definition 3.22 at infinity is the p-adic completion after inverting
the orientation (Ogus.tex line 524 for `A⟨1/I⟩`; lines 887–901 and 1897–1913).
-/

noncomputable section

namespace PrimitivePurity

universe u v

section Completion

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable (I : Ideal R) (J : Ideal S)

variable (f : ∀ n : ℕ, R ⧸ I ^ n →+* S ⧸ J ^ n)
    (hf : ∀ {m n} (h : m ≤ n), (Ideal.Quotient.factorPow J h).comp (f n) =
      (f m).comp (Ideal.Quotient.factorPow I h))

include hf in
private lemma levels_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow J h).comp ((f n).comp (AdicCompletion.evalₐ I n).toRingHom) =
      (f m).comp (AdicCompletion.evalₐ I m).toRingHom := by
  rw [← RingHom.comp_assoc, hf h, RingHom.comp_assoc]
  exact congrArg (f m).comp (OrientedTransversalRegularPrism.factorPow_comp_evalₐ I h)

private def liftLevels : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J (fun n => (f n).comp (AdicCompletion.evalₐ I n).toRingHom)
    (fun h => levels_compatible I J f hf h)

private lemma eval_liftLevels (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (liftLevels I J f hf x) = f n (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftRingHom _ _ (fun h => levels_compatible I J f hf h) n x

variable (g : R →+* S) (h : I ≤ J.comap g)

include h in
lemma pow_le_comap_pow (n : ℕ) : I ^ n ≤ (J ^ n).comap g := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) n

private lemma quotientMap_compatible {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp (Ideal.quotientMap _ g (pow_le_comap_pow I J g h n)) =
      (Ideal.quotientMap _ g (pow_le_comap_pow I J g h m)).comp (Ideal.Quotient.factorPow I hmn) := by
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun _ => rfl

/-- A ring homomorphism preserving the ideals induces a homomorphism on completions. -/
def adicMap : AdicCompletion I R →+* AdicCompletion J S :=
  liftLevels I J (fun n => Ideal.quotientMap _ g (pow_le_comap_pow I J g h n))
    (fun hmn => quotientMap_compatible I J g h hmn)

/-- Evaluation of the induced homomorphism is the map of quotient rings. -/
lemma evalₐ_adicMap (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (adicMap I J g h x) =
      Ideal.quotientMap _ g (pow_le_comap_pow I J g h n) (AdicCompletion.evalₐ I n x) :=
  eval_liftLevels _ _ _ (fun hmn => quotientMap_compatible I J g h hmn) n x

lemma adicMap_algebraMap (x : R) :
    adicMap I J g h (algebraMap R _ x) = algebraMap S _ (g x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalₐ_adicMap]
  change Ideal.quotientMap _ _ _ (AdicCompletion.evalₐ I n (AdicCompletion.of I R x)) =
    AdicCompletion.evalₐ J n (AdicCompletion.of J S (g x))
  rw [AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

end Completion

section CompletedAway

variable {R : Type u} [CommRing R] (p : ℕ) (d : R)

private abbrev padicIdeal (B : Type u) [CommRing B] := Ideal.span {(p : B)}
private abbrev awayIdeal := padicIdeal p (Localization.Away d)
private abbrev Level (n : ℕ) := Localization.Away d ⧸ (awayIdeal p d) ^ n
private abbrev residue (n : ℕ) : R →+* Level p d n :=
  (Ideal.Quotient.mk _).comp (toLoc d)

private lemma residue_ext {n : ℕ} {T : Type u} [CommRing T]
    {f g : Level p d n →+* T} (h : ∀ x, f (residue p d n x) = g (residue p d n x)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  exact RingHom.ext h

private lemma pow_cast_zero (n : ℕ) : (p : Level p d n) ^ n = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk ((awayIdeal p d) ^ n)), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _

variable (φ : R →+* R) (hu : ∀ n, IsUnit (residue p d n (φ d)))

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

private lemma frobLevel_residue (n : ℕ) (x : R) :
    frobLevel p d φ hu n (residue p d n x) = residue p d n (φ x) := by
  change Localization.awayLift _ d (hu n) (toLoc d x) = _
  exact RingHom.congr_fun (IsLocalization.Away.lift_comp (S := Localization.Away d) d (g := (residue p d n).comp φ) (hu n)) x

private lemma frobLevel_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (awayIdeal p d) h).comp (frobLevel p d φ hu n) =
      (frobLevel p d φ hu m).comp (Ideal.Quotient.factorPow (awayIdeal p d) h) := by
  apply residue_ext p d
  intro x
  change Ideal.Quotient.factorPow _ h (frobLevel p d φ hu n (residue p d n x)) =
    frobLevel p d φ hu m (residue p d m x)
  rw [frobLevel_residue, frobLevel_residue]
  rfl

private def completedAwayFrob :
    AdicCompletion (awayIdeal p d) (Localization.Away d) →+*
      AdicCompletion (awayIdeal p d) (Localization.Away d) :=
  liftLevels _ _ (frobLevel p d φ hu) (fun h => frobLevel_compatible p d φ hu h)

private lemma eval_completedAwayFrob (n : ℕ) (x : AdicCompletion (awayIdeal p d) (Localization.Away d)) :
    AdicCompletion.evalₐ _ n (completedAwayFrob p d φ hu x) =
      frobLevel p d φ hu n (AdicCompletion.evalₐ _ n x) :=
  eval_liftLevels _ _ _ (fun h => frobLevel_compatible p d φ hu h) n x

private lemma completedAwayFrob_algebraMap (x : R) :
    completedAwayFrob p d φ hu (algebraMap R _ x) =
      algebraMap R (AdicCompletion (awayIdeal p d) (Localization.Away d)) (φ x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [eval_completedAwayFrob, AdicCompletion.algebraMap_apply,
    AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  exact frobLevel_residue p d φ hu n x

end CompletedAway

namespace OrientedTransversalRegularPrism

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)

/-- The p-completion of A[1/d]. -/
abbrev AEt := AdicCompletion (awayIdeal p P.d) (Localization.Away P.d)

/-- The p-completion of the localization of the complete local ring at d. -/
abbrev ALocEt (q : P.Ass) :=
  AdicCompletion (awayIdeal p (algebraMap A (P.ALoc q) P.d))
    (Localization.Away (algebraMap A (P.ALoc q) P.d))

abbrev dEt : P.AEt := algebraMap A P.AEt P.d

abbrev locToLocEt (q : P.Ass) : P.ALoc q →+* P.ALocEt q := algebraMap _ _

abbrev dLocEt (q : P.Ass) : P.ALocEt q := P.locToLocEt q (algebraMap A (P.ALoc q) P.d)

omit [Fact p.Prime] in
private lemma padicIdeal_le_comap {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) :
    padicIdeal p R ≤ (padicIdeal p S).comap g := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact Ideal.mem_span_singleton_self _

/-- The étale chart map induced on p-completions by localization. -/
def etToLocEt (q : P.Ass) : P.AEt →+* P.ALocEt q :=
  adicMap _ _ (etMap P.d P.ALoc q) (padicIdeal_le_comap _)

lemma etToLocEt_comp_algebraMap (q : P.Ass) :
    (P.etToLocEt q).comp (algebraMap A P.AEt) =
      (P.locToLocEt q).comp (algebraMap A (P.ALoc q)) := by
  apply RingHom.ext
  intro x
  change adicMap _ _ (etMap P.d P.ALoc q) (padicIdeal_le_comap _)
    (algebraMap (Localization.Away P.d) P.AEt (toLoc P.d x)) = _
  rw [adicMap_algebraMap]
  exact congrArg (algebraMap _ _) (RingHom.congr_fun (etMap_comp_algebraMap P.d P.ALoc q) x)

lemma etToLocEt_d (q : P.Ass) : P.etToLocEt q P.dEt = P.dLocEt q :=
  RingHom.congr_fun (P.etToLocEt_comp_algebraMap q) P.d

lemma locToLocEt_d (q : P.Ass) :
    P.locToLocEt q (algebraMap A (P.ALoc q) P.d) = P.dLocEt q := rfl

private lemma unitEtLevel (n : ℕ) : IsUnit (residue p P.d n (P.φ P.d)) := by
  apply P.isUnit_φ_d _ n
  · rw [map_pow, map_natCast, pow_cast_zero]
  · exact (IsLocalization.Away.algebraMap_isUnit P.d).map (Ideal.Quotient.mk _)

private lemma unitLocEtLevel (q : P.Ass) (n : ℕ) :
    IsUnit (residue p (algebraMap A (P.ALoc q) P.d) n
      (P.φALoc q (algebraMap A (P.ALoc q) P.d))) := by
  rw [P.φALoc_algebraMap]
  apply P.isUnit_φ_d ((residue p _ n).comp (algebraMap A (P.ALoc q))) n
  · rw [map_pow, map_natCast, pow_cast_zero]
  · exact (IsLocalization.Away.algebraMap_isUnit _).map (Ideal.Quotient.mk _)

/-- Frobenius on the completed étale ring, lifted from all its finite levels. -/
def φEt : P.AEt →+* P.AEt := completedAwayFrob p P.d P.φ P.unitEtLevel

/-- Frobenius on the completed overlap, induced by the complete local Frobenius. -/
def φLocEt (q : P.Ass) : P.ALocEt q →+* P.ALocEt q :=
  completedAwayFrob p _ (P.φALoc q) (P.unitLocEtLevel q)

lemma algebraMap_comp_φEt : (algebraMap A P.AEt).comp P.φ = P.φEt.comp (algebraMap A P.AEt) :=
  RingHom.ext fun x => (completedAwayFrob_algebraMap _ _ _ _ x).symm

lemma locToLocEt_comp_φALoc (q : P.Ass) :
    (P.locToLocEt q).comp (P.φALoc q) = (P.φLocEt q).comp (P.locToLocEt q) :=
  RingHom.ext fun x => (completedAwayFrob_algebraMap _ _ _ _ x).symm

lemma etToLocEt_comp_φEt (q : P.Ass) :
    (P.etToLocEt q).comp P.φEt = (P.φLocEt q).comp (P.etToLocEt q) := by
  let d' := algebraMap A (P.ALoc q) P.d
  let g := etMap P.d P.ALoc q
  let gₙ (n : ℕ) := Ideal.quotientMap _ g
    (pow_le_comap_pow (awayIdeal p P.d) (awayIdeal p d') g (padicIdeal_le_comap g) n)
  have hg (n : ℕ) (a : A) :
      gₙ n (residue p P.d n a) = residue p d' n (algebraMap A (P.ALoc q) a) :=
    congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (etMap_comp_algebraMap P.d P.ALoc q) a)
  have h (n : ℕ) : (gₙ n).comp (frobLevel p P.d P.φ P.unitEtLevel n) =
      (frobLevel p d' (P.φALoc q) (P.unitLocEtLevel q) n).comp (gₙ n) := by
    apply residue_ext p P.d
    intro a
    change gₙ n (frobLevel p P.d P.φ P.unitEtLevel n (residue p P.d n a)) =
      frobLevel p d' (P.φALoc q) (P.unitLocEtLevel q) n (gₙ n (residue p P.d n a))
    rw [frobLevel_residue, hg, hg, frobLevel_residue, P.φALoc_algebraMap]
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [RingHom.comp_apply, etToLocEt, φEt, φLocEt, evalₐ_adicMap, eval_completedAwayFrob]
  exact RingHom.congr_fun (h n) _

end OrientedTransversalRegularPrism

end PrimitivePurity
