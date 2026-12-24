import PrimitivePurity.Defs.Prism
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Localization.Module

/-!
# The Frobenius of `A_{L_𝔭}` is the unique compatible lift

Source: arXiv:2606.22637v1, Construction 2.15 and Prop. 2.16(ii) (`Ogus.tex` lines 887–912, 922–925):
the `δ`-structure of `A_{L_𝔭}` is the unique one compatible with `A`.

Characterization of `OrientedTransversalRegularPrism.φALoc` (deviation V9):
* `φALoc_existsUnique`, `eq_φALoc_iff`: it is the unique ring endomorphism of `A_{L_𝔭}` that agrees
  with `φ_A` on the image of `A` (no continuity assumption on competitors);
* `φALoc_frobenius_lift`, `existsUnique_δ_ALoc`: it is a Frobenius lift on all of `A_{L_𝔭}`, with a
  unique `δ`-value at every element (`A_{L_𝔭}` is `p`-torsionfree).
-/

namespace PrimitivePurity

universe u

section AdicCompletion

variable {R : Type u} [CommRing R] (I : Ideal R)

private theorem ker_evalₐ_eq_map (hI : I.FG) (k : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I k).toRingHom =
      (I ^ k).map (algebraMap R (AdicCompletion I R)) := by
  ext x
  trans x ∈ (AdicCompletion.eval I R k).ker
  · have eq : I ^ k • (⊤ : Ideal R) = I ^ k := by simp [smul_eq_mul]
    change (Ideal.quotientEquivAlgOfEq R eq) (AdicCompletion.eval I R k x) = 0 ↔ _
    exact map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq R eq).injective
  · simp [← AdicCompletion.pow_smul_top_eq_ker_eval hI]

/-- A ring endomorphism of the completion that extends `φ` acts at each finite level by the map
induced by `φ`. No continuity assumption is made on `ψ`. -/
private theorem evalₐ_eq_quotientMap (hI : I.FG) (φ : R →+* R)
    (hφ : ∀ k : ℕ, I ^ k ≤ (I ^ k).comap φ)
    (ψ : AdicCompletion I R →+* AdicCompletion I R)
    (h : ψ.comp (algebraMap R _) = (algebraMap R _).comp φ) (k : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ I k (ψ x) =
      Ideal.quotientMap (I ^ k) φ (hφ k) (AdicCompletion.evalₐ I k x) := by
  let ι := algebraMap R (AdicCompletion I R)
  let ev := (AdicCompletion.evalₐ I k).toRingHom
  have stable : (RingHom.ker ev).map ψ ≤ RingHom.ker ev := by
    dsimp only [ev]
    rw [ker_evalₐ_eq_map I hI, Ideal.map_map, h, ← Ideal.map_map]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr (hφ k))
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ev x)
  have hev (s : R) : ev (ι s) = Ideal.Quotient.mk (I ^ k) s := AdicCompletion.evalₐ_of I k s
  have hd : x - ι r ∈ RingHom.ker ev := by
    rw [RingHom.mem_ker, map_sub, hev, hr, sub_self]
  have hdiff : ψ (x - ι r) ∈ RingHom.ker ev := Ideal.map_le_iff_le_comap.mp stable hd
  rw [RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at hdiff
  change ev (ψ x) = Ideal.quotientMap (I ^ k) φ (hφ k) (ev x)
  have hι : ψ (ι r) = ι (φ r) := RingHom.congr_fun h r
  rw [hdiff, hι, hev, ← hr, Ideal.quotientMap_mk]

end AdicCompletion

namespace OrientedTransversalRegularPrism

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
  (P : OrientedTransversalRegularPrism p A) (q : P.Ass)

/-- `φ_{A_{L_𝔭}}` is the unique ring endomorphism of `A_{L_𝔭}` compatible with `φ_A`. -/
theorem φALoc_existsUnique :
    ∃! ψ : P.ALoc q →+* P.ALoc q, ∀ a : A,
      ψ (algebraMap A _ a) = algebraMap A _ (P.φ a) := by
  refine ⟨P.φALoc q, P.φALoc_algebraMap q, ?_⟩
  intro ψ hψ
  let S := Localization.AtPrime (q : Ideal A)
  let J := P.locIdeal q
  have hI : J.FG := Submodule.fg_span (Set.Finite.insert _ (Set.finite_singleton _))
  have hS : ψ.comp (algebraMap S _) = (algebraMap S _).comp (P.φLocal q) := by
    apply IsLocalization.ringHom_ext (q : Ideal A).primeCompl
    apply RingHom.ext
    intro a
    change ψ (algebraMap S _ (algebraMap A S a)) = algebraMap S _ (P.φLocal q (algebraMap A S a))
    rw [OrientedTransversalRegularPrism.φLocal, Localization.localRingHom_to_map,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hψ]
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro k
  rw [evalₐ_eq_quotientMap J hI (P.φLocal q) (P.pow_le_comap q) ψ hS k x]
  exact (AdicCompletion.evalₐ_liftRingHom _ _ (fun hle => P.φALoc_compat q hle) k x).symm

/-- A ring endomorphism of `A_{L_𝔭}` equals `φ_{A_{L_𝔭}}` iff it is compatible with `φ_A`. -/
theorem eq_φALoc_iff (ψ : P.ALoc q →+* P.ALoc q) :
    ψ = P.φALoc q ↔ ∀ a : A, ψ (algebraMap A _ a) = algebraMap A _ (P.φ a) := by
  constructor
  · rintro rfl
    exact P.φALoc_algebraMap q
  · intro h
    exact (P.φALoc_existsUnique q).unique h (P.φALoc_algebraMap q)

local notation "S₀" => Localization.AtPrime (q : Ideal A)
local notation "J" => P.locIdeal q
local notation "C" => P.ALoc q
local notation "φs" => P.φLocal q
local notation "φc" => P.φALoc q

private theorem φLocal_frobenius_lift (z : S₀) : (p : S₀) ∣ (φs) z - z ^ p := by
  let π := Ideal.Quotient.mk (Ideal.span {(p : S₀)})
  let ι := algebraMap A S₀
  have hA (a : A) : π ((φs) (ι a)) = π (ι a) ^ p := by
    rw [OrientedTransversalRegularPrism.φLocal, Localization.localRingHom_to_map, ← map_pow,
      ← map_pow]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub, Ideal.mem_span_singleton]
    simpa only [map_natCast] using map_dvd ι (P.frobenius_lift a)
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (q : Ideal A).primeCompl z
  have h₁ := congrArg (fun y => π ((φs) y)) hs
  have h₂ := congrArg (fun y => π y ^ p) hs
  change π ((φs) (z * ι s)) = π ((φs) (ι a)) at h₁
  change π (z * ι s) ^ p = π (ι a) ^ p at h₂
  rw [map_mul, map_mul, hA, hA] at h₁
  rw [map_mul, mul_pow] at h₂
  have hu := ((IsLocalization.map_units S₀ s).map π).pow p
  have he := hu.mul_right_cancel (h₁.trans h₂.symm)
  rw [← map_pow] at he
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)

private theorem isSMulRegular_p_local : IsSMulRegular S₀ (p : S₀) := by
  simpa only [map_natCast] using (P.p_regular.of_flat (S := S₀))

/-- `A_{L_𝔭}` is `p`-torsionfree. -/
theorem isSMulRegular_p_ALoc : IsSMulRegular C (p : C) := by
  let := P.regular
  simpa only [map_natCast] using ((P.isSMulRegular_p_local q).of_flat (S := C))

/-- `φ_{A_{L_𝔭}}` is a Frobenius lift on all of `A_{L_𝔭}` (not only on the image of `A`). -/
theorem φALoc_frobenius_lift (x : C) : (p : C) ∣ (φc) x - x ^ p := by
  let := P.regular
  let Ip := Ideal.span {(p : S₀)}
  let mulP : S₀ →ₗ[S₀] S₀ := (p : S₀) • LinearMap.id
  let red := Ip.mkQ
  have hm : Function.Injective mulP := P.isSMulRegular_p_local q
  have hs : Function.Surjective red := Ip.mkQ_surjective
  have he : Function.Exact mulP red := by
    intro z
    change Submodule.Quotient.mk z = (0 : S₀ ⧸ Ip) ↔ ∃ w, (p : S₀) * w = z
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.trans ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩,
      fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩
  let y := (φc) x - x ^ p
  have hy : AdicCompletion.map J red y = 0 := by
    apply AdicCompletion.ext
    intro k
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J k x)
    have hk : AdicCompletion.evalₐ J k y = Ideal.Quotient.mk _ ((φs) a - a ^ p) := by
      change AdicCompletion.evalₐ J k ((φc) x - x ^ p) = _
      rw [map_sub, map_pow, OrientedTransversalRegularPrism.φALoc,
        AdicCompletion.evalₐ_liftRingHom _ _ (fun hle => P.φALoc_compat q hle)]
      simp only [RingHom.comp_apply, RingHom.coe_coe, ← ha, Ideal.quotientMap_mk, map_sub, map_pow]
    have hv : y.val k = Submodule.Quotient.mk ((φs) a - a ^ p) := by
      change AdicCompletion.eval J S₀ k y = _
      rw [← AdicCompletion.factor_evalₐ_eq_eval J y (by simp [smul_eq_mul]), hk]
      rfl
    have hr : red ((φs) a - a ^ p) = 0 :=
      (Submodule.Quotient.mk_eq_zero Ip).mpr
        (Ideal.mem_span_singleton.mpr (P.φLocal_frobenius_lift q a))
    rw [AdicCompletion.map_val_apply, hv, LinearMap.reduceModIdeal_apply, hr]
    rfl
  obtain ⟨w, hw⟩ := (AdicCompletion.map_exact (I := J) hm he hs y).mp hy
  refine ⟨w, ?_⟩
  change y = (p : C) * w
  rw [← hw]
  simp only [mulP, map_smul, AdicCompletion.map_id, LinearMap.smul_apply, LinearMap.id_apply]
  rw [Algebra.smul_def, map_natCast]

/-- The `δ`-structure of `A_{L_𝔭}`: every element has a unique `δ`-value for `φ_{A_{L_𝔭}}`. -/
theorem existsUnique_δ_ALoc (x : C) : ∃! t : C, (φc) x = x ^ p + p * t := by
  obtain ⟨t, ht⟩ := P.φALoc_frobenius_lift q x
  refine ⟨t, by change (φc) x = x ^ p + p * t; rw [← ht]; abel, ?_⟩
  intro s hs
  apply P.isSMulRegular_p_ALoc q
  change (p : C) * s = p * t
  rw [← ht, hs]
  abel

end OrientedTransversalRegularPrism

end PrimitivePurity
