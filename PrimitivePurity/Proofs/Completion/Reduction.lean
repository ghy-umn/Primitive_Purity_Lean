import PrimitivePurity.Infinite.Defs.Completion
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Localization.Ideal

/-!
# Reduction of the completed localization

At every level, including zero, reduction commutes with completion and with
localization away from the orientation. See Ogus.tex lines 929–941
and 1897–1913.
-/

noncomputable section

namespace PrimitivePurity.CompletedAway

variable {R : Type*} [CommRing R] (p : ℕ) (d : R)

private abbrev L := Localization.Away d
private abbrev I := Ideal.span {(p : L d)}
private abbrev C := AdicCompletion (I p d) (L d)
private abbrev J (n : ℕ) := Ideal.span {(p : R) ^ n}
private abbrev Q (n : ℕ) := L d ⧸ I p d ^ n
private abbrev D (n : ℕ) := Localization.Away (Ideal.Quotient.mk (J (R := R) p n) d)

private lemma map_pow_ideal (n : ℕ) :
    (J (R := R) p n).map (toLoc d) = I p d ^ n := by
  simp only [J, I, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
    Ideal.span_singleton_pow]

private def modToLevel (n : ℕ) : R ⧸ J (R := R) p n →+* Q p d n :=
  Ideal.quotientMap _ (toLoc d) (Ideal.map_le_iff_le_comap.mp (map_pow_ideal p d n).le)

private local instance (n : ℕ) : Algebra (R ⧸ J (R := R) p n) (Q p d n) :=
  (modToLevel p d n).toAlgebra

private local instance (n : ℕ) :
    IsLocalization.Away (Ideal.Quotient.mk (J (R := R) p n) d) (Q p d n) := by
  let π := Ideal.Quotient.mk (J (R := R) p n)
  simpa only [IsLocalization.Away, ← Submonoid.map_powers] using
    (IsLocalization.of_surjective (Submonoid.powers d) (L d) π Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (I p d ^ n)) Ideal.Quotient.mk_surjective rfl
      (by rw [Ideal.mk_ker, Ideal.mk_ker]; exact (map_pow_ideal p d n).ge))

private def levelEquiv (n : ℕ) : Q p d n ≃+* D p d n :=
  (IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk (J p n) d))
    (Q p d n) (D p d n)).toRingEquiv

private lemma levelEquiv_base (n : ℕ) (a : R) :
    levelEquiv p d n (Ideal.Quotient.mk _ (toLoc d a)) =
      toLoc (Ideal.Quotient.mk (J p n) d) (Ideal.Quotient.mk _ a) :=
  (IsLocalization.algEquiv _ (Q p d n) (D p d n)).commutes (Ideal.Quotient.mk _ a)

/-- Reduction of the completed localization to the localized reduction. -/
def reduce (n : ℕ) : C p d →+* D p d n :=
  (levelEquiv p d n).toRingHom.comp (AdicCompletion.evalₐ (I p d) n).toRingHom

theorem reduce_algebraMap (n : ℕ) (a : R) :
    reduce p d n (algebraMap R (C p d) a) =
      toLoc (Ideal.Quotient.mk (J p n) d) (Ideal.Quotient.mk _ a) := by
  change levelEquiv p d n (AdicCompletion.evalₐ _ n (AdicCompletion.of _ _ (toLoc d a))) = _
  rw [AdicCompletion.evalₐ_of, levelEquiv_base]

private lemma ker_eval (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ (I p d) n).toRingHom =
      Ideal.span {(p : C p d) ^ n} := by
  have h : RingHom.ker (AdicCompletion.evalₐ (I p d) n).toRingHom =
      ((I p d) ^ n).map (algebraMap (L d) (C p d)) := by
    ext x
    trans x ∈ (AdicCompletion.eval (I p d) (L d) n).ker
    · have eq : (I p d) ^ n • (⊤ : Ideal (L d)) = (I p d) ^ n := by simp [smul_eq_mul]
      change (Ideal.quotientEquivAlgOfEq (L d) eq) _ = 0 ↔ _
      exact map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq (L d) eq).injective
    · simp [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _)]
  rw [h, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

private lemma ker_reduce (n : ℕ) : RingHom.ker (reduce p d n) = Ideal.span {(p : C p d) ^ n} := by
  rw [← ker_eval p d n]
  ext x
  exact map_eq_zero_iff _ (levelEquiv p d n).injective

/-- The canonical ring isomorphism from the reduction of the completed chart. -/
def quotEquiv (n : ℕ) : C p d ⧸ Ideal.span {(p : C p d) ^ n} ≃+* D p d n :=
  (Ideal.quotEquivOfEq (ker_reduce p d n).symm).trans <|
    RingHom.quotientKerEquivOfSurjective ((levelEquiv p d n).surjective.comp
      (AdicCompletion.surjective_evalₐ (I p d) n) : Function.Surjective (reduce p d n))

theorem quotEquiv_mk (n : ℕ) (x : C p d) :
    quotEquiv p d n (Ideal.Quotient.mk _ x) = reduce p d n x :=
  rfl

/-- Finite reductions jointly detect equality in the completed chart. -/
theorem ext_reduce {x y : C p d} (h : ∀ n, reduce p d n x = reduce p d n y) : x = y :=
  AdicCompletion.ext_evalₐ fun n => (levelEquiv p d n).injective (h n)

/-- Maps to a ring killed by a power of p agree on the completed chart if they
agree on the original ring. First approximate modulo that power, then use the
universal property of localization. -/
theorem hom_ext {T : Type*} [CommRing T] (n : ℕ) (hp : (p : T) ^ n = 0)
    {f g : C p d →+* T} (h : ∀ a : R, f (algebraMap R _ a) = g (algebraMap R _ a)) : f = g := by
  have hL : f.comp (algebraMap (L d) _) = g.comp (algebraMap (L d) _) :=
    IsLocalization.ringHom_ext (Submonoid.powers d) (RingHom.ext h)
  have kill (k : C p d →+* T) : Ideal.span {(p : C p d) ^ n} ≤ RingHom.ker k := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, map_natCast, hp]
  apply RingHom.ext
  intro x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (I p d) n x)
  let y := algebraMap (L d) (C p d) a
  have hd : x - y ∈ Ideal.span {(p : C p d) ^ n} := by
    rw [← ker_eval, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact ha.symm.trans ((AdicCompletion.evalₐ (I p d) n).commutes a).symm
  have eqy (k : C p d →+* T) : k x = k y := by
    have hz := RingHom.mem_ker.mp (kill k hd)
    rwa [map_sub, sub_eq_zero] at hz
  exact (eqy f).trans ((RingHom.congr_fun hL a).trans (eqy g).symm)

end PrimitivePurity.CompletedAway
