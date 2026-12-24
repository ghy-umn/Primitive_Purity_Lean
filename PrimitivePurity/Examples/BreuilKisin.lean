import PrimitivePurity.Defs.Prism
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Topology.Algebra.Module.Compact
import StacksFrontier.RingTheory.RegularLocalRing.Criteria

/-!
# The Breuil–Kisin prism over the p-adic integers

The orientation is `X - p` and Frobenius sends `X` to `X ^ p` while fixing the coefficients.
This gives an example of the hypotheses in `Ogus.tex`, lines 447–452 and 635–640.
-/

namespace PrimitivePurity.Examples

open PowerSeries

variable {p : ℕ} [Fact p.Prime]

private abbrev Series (p : ℕ) [Fact p.Prime] := PowerSeries ℤ_[p]

private theorem series_p_ne_zero : (p : Series p) ≠ 0 := by
  intro h
  exact (PadicInt.prime_p (p := p)).ne_zero (by simpa using congrArg constantCoeff h)

private theorem residue_series_p_eq_zero : (p : PowerSeries (ZMod p)) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ZMod p)), ZMod.natCast_self, map_zero]

/-- Reduction modulo `p` has kernel `(p)` also on power series. -/
private theorem reduction_eq_zero_iff (f : Series p) :
    PowerSeries.map PadicInt.toZMod f = 0 ↔ (p : Series p) ∣ f := by
  constructor
  · intro hf
    have hcoeff (n : ℕ) : (p : ℤ_[p]) ∣ coeff n f := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
        RingHom.mem_ker]
      simpa only [coeff_map, map_zero] using congrArg (coeff n) hf
    choose g hg using hcoeff
    refine ⟨PowerSeries.mk g, PowerSeries.ext fun n => ?_⟩
    simpa only [coeff_natCast_mul, coeff_mk] using hg n
  · rintro ⟨g, rfl⟩
    simp [residue_series_p_eq_zero]

private theorem expand_frobenius_lift (f : Series p) :
    (p : Series p) ∣ expand p (Fact.out : p.Prime).ne_zero f - f ^ p := by
  apply (reduction_eq_zero_iff _).mp
  rw [map_sub, map_pow, map_expand, sub_eq_zero]
  simpa only [ZMod.card] using
    FiniteField.PowerSeries.expand_card (PowerSeries.map PadicInt.toZMod f)

private theorem orientation_ne_zero :
    (X - C (p : ℤ_[p]) : Series p) ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp only [map_sub, coeff_one_X, coeff_C, one_ne_zero, ite_false, sub_zero, map_zero] at this

private theorem orientation_not_unit :
    ¬ IsUnit (X - C (p : ℤ_[p]) : Series p) := by
  rw [isUnit_iff_constantCoeff]
  simpa using (PadicInt.p_nonunit (p := p))

/-- In the quotient by `(d, φ d)`, both `X = p` and `X ^ p = p`.
Since `1 - X ^ (p - 1)` is a unit, these force `p = 0`. -/
private theorem orientation_distinguished :
    (p : Series p) ∈ Ideal.span {X - C (p : ℤ_[p]),
      expand p (Fact.out : p.Prime).ne_zero (X - C (p : ℤ_[p]))} := by
  rw [map_sub, expand_X, expand_C, map_natCast]
  let I : Ideal (Series p) := Ideal.span {X - (p : Series p), X ^ p - (p : Series p)}
  have hd : X - (p : Series p) ∈ I := Ideal.subset_span (by simp)
  have hφ : X ^ p - (p : Series p) ∈ I := Ideal.subset_span (by simp)
  have hp := (Fact.out : p.Prime).two_le
  have he : p - 1 + 1 = p := by omega
  have hu : IsUnit (1 - (X : Series p) ^ (p - 1)) := by
    rw [isUnit_iff_constantCoeff]
    simp [show p - 1 ≠ 0 by omega]
  have hx : (1 - X ^ (p - 1)) * (X : Series p) ∈ I := by
    rw [sub_mul, one_mul, ← pow_succ, he]
    simpa using I.sub_mem hd hφ
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hx
  have hX : (X : Series p) ∈ I := by simpa using I.mul_mem_left (↑u⁻¹ : Series p) hx
  simpa using I.sub_mem hX hd

/-- Evaluation at `X = p`, obtained by Weierstrass division by the monic linear polynomial. -/
noncomputable def breuilKisinQuotientEquiv :
    (PowerSeries ℤ_[p] ⧸ Ideal.span {X - C (p : ℤ_[p])}) ≃ₐ[ℤ_[p]] ℤ_[p] := by
  have h : (Polynomial.X - Polynomial.C (p : ℤ_[p])).IsDistinguishedAt
      (IsLocalRing.maximalIdeal ℤ_[p]) := by
    refine { monic := Polynomial.monic_X_sub_C _, mem := ?_ }
    intro i hi
    rw [Polynomial.natDegree_X_sub_C] at hi
    obtain rfl : i = 0 := by omega
    simpa using (IsLocalRing.maximalIdeal ℤ_[p]).neg_mem (PadicInt.p_nonunit (p := p))
  refine (Ideal.quotientEquivAlgOfEq ℤ_[p] ?_).trans
    (h.algEquivQuotient.symm.trans (Polynomial.quotientSpanXSubCAlgEquiv (p : ℤ_[p])))
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]

private theorem orientation_transversal :
    IsSMulRegular (Series p ⧸ Ideal.span {X - C (p : ℤ_[p])})
      (Ideal.Quotient.mk (Ideal.span {X - C (p : ℤ_[p])}) (p : Series p)) := by
  let e := breuilKisinQuotientEquiv (p := p)
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  apply e.injective
  simpa only [smul_eq_mul, map_mul, map_natCast, map_zero,
    mul_eq_zero, (PadicInt.prime_p (p := p)).ne_zero, false_or] using congrArg e hx

private theorem span_p_orientation :
    Ideal.span {(p : Series p), X - C (p : ℤ_[p])} = IsLocalRing.maximalIdeal (Series p) := by
  rw [map_natCast, Ideal.span_pair_sub_left, Ideal.span_pair_comm]
  have hX : (X : Series p) ∈ IsLocalRing.maximalIdeal (Series p) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
    simp
  have h := eq_span_insert_X_of_X_mem_of_span_eq hX (S := {(p : ℤ_[p])}) (by
    rw [IsLocalRing.map_maximalIdeal_of_surjective _ constantCoeff_surj,
      PadicInt.maximalIdeal_eq_span_p])
  simpa using h.symm

/-- Away from the closed point each prime is principal. For primes avoiding `X` use the
power-series generator bound. The only nonmaximal prime containing `X` is `(X)`, since the
constant-coefficient quotient is a DVR. -/
private theorem nonmaximal_prime_principal (q : Ideal (Series p)) [hq : q.IsPrime]
    (hn : ¬ q.IsMaximal) : q.IsPrincipal := by
  by_cases hX : X ∈ q
  · let c : Series p →+* ℤ_[p] := constantCoeff
    have hk : RingHom.ker c ≤ q := by
      intro f hf
      exact q.mem_of_dvd (X_dvd_iff.mpr hf) hX
    have hc : (q.map c).comap c = q := by
      rw [Ideal.comap_map_of_surjective' c constantCoeff_surj, sup_of_le_left hk]
    have hq' : (q.map c).IsPrime := Ideal.map_isPrime_of_surjective constantCoeff_surj hk
    have hbot : q.map c = ⊥ := by
      by_contra h
      have := hq'.isMaximal h
      exact hn (hc ▸ Ideal.comap_isMaximal_of_surjective c constantCoeff_surj)
    rw [← hc, hbot]
    refine ⟨X, ?_⟩
    ext f
    exact (X_dvd_iff (φ := f)).symm.trans Ideal.mem_span_singleton.symm
  · obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (q.map constantCoeff)).principal
    obtain ⟨s, hs, _, hcard⟩ :=
      exist_eq_span_eq_ncard_of_X_notMem hX ha.symm (Set.finite_singleton a)
    rw [Set.ncard_singleton, Set.ncard_eq_one] at hcard
    obtain ⟨f, rfl⟩ := hcard
    exact ⟨f, hs⟩

private theorem series_regular : IsRegularRing (Series p) := by
  rw [isRegularRing_iff]
  intro q hq
  by_cases hm : q.IsMaximal
  · obtain rfl := IsLocalRing.eq_maximalIdeal hm
    let e := IsLocalization.atUnits (Series p) (IsLocalRing.maximalIdeal (Series p)).primeCompl
      (S := Localization.AtPrime (IsLocalRing.maximalIdeal (Series p)))
      (fun x => by simpa using! fun a => a)
    have := PowerSeries.isRegularLocalRing ℤ_[p]
    exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  · let S := Localization.AtPrime q
    have := nonmaximal_prime_principal q hm
    have hprin : (IsLocalRing.maximalIdeal S).IsPrincipal := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q S]
      infer_instance
    have : IsNoetherianRing S := IsLocalization.isNoetherianRing q.primeCompl S inferInstance
    have : IsPrincipalIdealRing S :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 5 1).mp hprin
    infer_instance

open scoped PowerSeries.WithPiTopology in
/-- Congruence classes modulo the powers of the maximal ideal are closed in the compact
coefficientwise topology. Their nested intersection supplies an adic limit. -/
private theorem series_complete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Series p)) (Series p) := by
  let I := IsLocalRing.maximalIdeal (Series p)
  have : CompactSpace (Series p) := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → ℤ_[p]))
  refine { prec' := ?_ }
  intro f hf
  let B (n : ℕ) : Set (Series p) := {x | f n - x ∈ I ^ n}
  have hclosed (n : ℕ) : IsClosed (B n) :=
    (IsNoetherianRing.isClosed_ideal (I ^ n)).preimage (continuous_const.sub continuous_id)
  have hnest (n : ℕ) : B (n + 1) ⊆ B n := by
    intro x hx
    have hfn : f n - f (n + 1) ∈ I ^ n := by simpa [SModEq.sub_mem, I] using hf n.le_succ
    simpa [B] using (I ^ n).add_mem hfn (Ideal.pow_le_pow_right n.le_succ hx)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B hnest
    (fun n => ⟨f n, by simp [B]⟩) (hclosed 0).isCompact hclosed
  exact ⟨x, fun n => by simpa [SModEq.sub_mem, I, B] using (Set.mem_iInter.mp hx n : x ∈ B n)⟩

/-- The Breuil–Kisin prism on `ℤ_[p]⟦X⟧` with orientation `X - p`. -/
noncomputable def breuilKisin : OrientedTransversalRegularPrism p (PowerSeries ℤ_[p]) where
  φ := (expand p (Fact.out : p.Prime).ne_zero).toRingHom
  frobenius_lift := expand_frobenius_lift
  d := X - C (p : ℤ_[p])
  regular := series_regular
  p_regular := (IsRegular.of_ne_zero series_p_ne_zero).isSMulRegular
  d_regular := (IsRegular.of_ne_zero orientation_ne_zero).isSMulRegular
  complete := span_p_orientation (p := p) ▸ series_complete
  distinguished := orientation_distinguished
  transversal := orientation_transversal

@[simp] theorem breuilKisin_φ_X : (breuilKisin (p := p)).φ X = X ^ p :=
  expand_X p (Fact.out : p.Prime).ne_zero

@[simp] theorem breuilKisin_φ_C (a : ℤ_[p]) : (breuilKisin (p := p)).φ (C a) = C a :=
  expand_C p (Fact.out : p.Prime).ne_zero a

/-- Taking the constant coefficient modulo `p` identifies the closed fiber with `𝔽_p`. -/
noncomputable def breuilKisinResidueEquiv :
    (PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p]), (breuilKisin (p := p)).d}) ≃+*
      ZMod p := by
  let r : Series p →+* ZMod p := PadicInt.toZMod.comp constantCoeff
  have hr : Function.Surjective r :=
    (ZMod.ringHom_surjective PadicInt.toZMod).comp constantCoeff_surj
  have hker := span_p_orientation.trans (IsLocalRing.ker_eq_maximalIdeal r hr).symm
  exact (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hr)

/-- The closed point is associated to the quotient by `(p, X - p)`. -/
theorem breuilKisin_ass_nonempty : Nonempty (breuilKisin (p := p)).Ass := by
  let I : Ideal (Series p) := Ideal.span {(p : Series p), X - C (p : ℤ_[p])}
  have hI : I.IsPrime := by
    dsimp only [I]
    rw [span_p_orientation]
    infer_instance
  exact ⟨⟨I, (isAssociatedPrime_iff_exists_injective_linearMap I (Series p ⧸ I)).mpr
    ⟨hI, LinearMap.id, Function.injective_id⟩⟩⟩

theorem breuilKisin_d_not_unit : ¬ IsUnit (breuilKisin (p := p)).d := orientation_not_unit

theorem nonvacuous : Nonempty (OrientedTransversalRegularPrism p (PowerSeries ℤ_[p])) :=
  ⟨breuilKisin⟩

end PrimitivePurity.Examples
