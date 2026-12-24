import PrimitivePurity.Defs.Prism
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Nakayama

/-!
# Injectivity and intersection at finite level

Source: `Ogus.tex` lines 862–869, 903–931 and 944–970,
with the finite-level source and reduction map of errata E5 and E9.
-/

universe u

namespace PrimitivePurity.OrientedTransversalRegularPrism

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)

private lemma dvd_quot_mk_iff {R : Type*} [CommRing R] (a b x : R) :
    Ideal.Quotient.mk (Ideal.span {b}) a ∣ Ideal.Quotient.mk _ x ↔ x ∈ Ideal.span {a, b} := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
    obtain ⟨z, hz⟩ := hy
    exact Ideal.mem_span_pair.mpr ⟨y, z, by linear_combination -hz⟩
  · intro h
    obtain ⟨y, z, h⟩ := Ideal.mem_span_pair.mp h
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨z, by linear_combination -h⟩

/-- Swap the two elements after taking a power of the second one. -/
private lemma regular_mod_power {R : Type*} [CommRing R] (d t : R)
    (hd : IsSMulRegular R d)
    (ht : IsSMulRegular (R ⧸ Ideal.span {d}) (Ideal.Quotient.mk (Ideal.span {d}) t)) (n : ℕ) :
    IsSMulRegular (R ⧸ Ideal.span {t ^ n}) (Ideal.Quotient.mk (Ideal.span {t ^ n}) d) := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  let π := Ideal.Quotient.mk (Ideal.span {d})
  have hπ : π d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self d)
  have h : (π t) ^ n * π y = 0 := by
    rw [← map_pow, ← map_mul, ← hy, map_mul, hπ, zero_mul]
  have hreg : IsLeftRegular ((π t) ^ n) := IsLeftRegular.pow n ht
  have hy' : π y = 0 := hreg (h.trans (mul_zero _).symm)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy')
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨z, hd (show d * x = d * (t ^ n * z) by rw [hy, hz]; ring)⟩

theorem isSMulRegular_dModP (n : ℕ) : IsSMulRegular (P.ModP n) (P.dModP n) := by
  exact regular_mod_power P.d (p : A) P.d_regular P.transversal n

private lemma flat_ALoc (q : P.Ass) : Module.Flat A (P.ALoc q) := by
  let := P.regular
  exact Module.Flat.trans A (Localization.AtPrime (q : Ideal A)) (P.ALoc q)

/-- Regularity on a principal quotient survives flat base change. -/
private lemma regular_quot_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (a b : R)
    (h : IsSMulRegular (R ⧸ Ideal.span {b}) (Ideal.Quotient.mk (Ideal.span {b}) a)) :
    IsSMulRegular (S ⧸ Ideal.span {algebraMap R S b})
      (Ideal.Quotient.mk (Ideal.span {algebraMap R S b}) (algebraMap R S a)) := by
  let I := Ideal.span {b}
  let J := I.map (algebraMap R S)
  have e : J = Ideal.span {algebraMap R S b} := by simp [J, I, Ideal.map_span]
  rw [← e]
  let : Module.Flat (R ⧸ I) (S ⧸ J) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv
  exact h.of_flat (S := S ⧸ J)

theorem isSMulRegular_d_ALocModP (n : ℕ) (𝔓 : P.Ass) :
    IsSMulRegular (P.ALocModP n 𝔓) (algebraMap (P.ModP n) (P.ALocModP n 𝔓) (P.dModP n)) := by
  let := P.flat_ALoc 𝔓
  have h := regular_quot_of_flat (S := P.ALoc 𝔓) P.d ((p : A) ^ n) (P.isSMulRegular_dModP n)
  have he : algebraMap A (P.ALoc 𝔓) ((p : A) ^ n) = (p : P.ALoc 𝔓) ^ n := by
    rw [map_pow, map_natCast]
  rw [he] at h
  exact h

/-- Localization at the associated primes of the quotient detects ideal membership
(Ogus 867, Stacks 0311). -/
private lemma mem_of_mem_at_associated {R : Type*} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (x : R)
    (hx : ∀ q : associatedPrimes R (R ⧸ J),
      algebraMap R (Localization.AtPrime (q : Ideal R)) x ∈
        J.map (algebraMap R (Localization.AtPrime (q : Ideal R)))) : x ∈ J := by
  by_contra h
  have hne : Ideal.Quotient.mk J x ≠ 0 := fun he => h (Ideal.Quotient.eq_zero_iff_mem.mp he)
  obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hne
  let q : associatedPrimes R (R ⧸ J) := ⟨Q, hQ⟩
  have : (q : Ideal R).IsPrime := hQ.isPrime
  obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (q : Ideal R).primeCompl _ J x).mp (hx q)
  apply hs (hle ?_)
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact hsx

/-- Reduction of the completion at level one detects membership in the defining ideal. -/
private lemma mem_of_mem_completion {R : Type*} [CommRing R] (I : Ideal R) (x : R)
    (h : algebraMap R (AdicCompletion I R) x ∈ I.map (algebraMap R (AdicCompletion I R))) :
    x ∈ I := by
  let ev := (AdicCompletion.evalₐ I 1).toRingHom
  have hev (r : R) : ev (algebraMap R _ r) = Ideal.Quotient.mk (I ^ 1) r :=
    AdicCompletion.evalₐ_of I 1 r
  have hle : I.map (algebraMap R (AdicCompletion I R)) ≤ RingHom.ker ev := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change ev (algebraMap R _ r) = 0
    rw [hev, Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact hr
  have hz := RingHom.mem_ker.mp (hle h)
  rwa [hev, Ideal.Quotient.eq_zero_iff_mem, pow_one] at hz

private lemma mem_span_pair_of_forall (x : A) (hx : ∀ q : P.Ass,
    algebraMap A (P.ALoc q) x ∈ Ideal.span {(p : P.ALoc q), algebraMap A (P.ALoc q) P.d}) :
    x ∈ Ideal.span {(p : A), P.d} := by
  let := P.regular
  apply mem_of_mem_at_associated _ x
  intro q
  let S := Localization.AtPrime (q : Ideal A)
  have hJ : (Ideal.span {(p : A), P.d}).map (algebraMap A S) = P.locIdeal q := by
    simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, locIdeal, S]
  rw [hJ]
  apply mem_of_mem_completion
  simpa only [locIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
    ← IsScalarTower.algebraMap_apply] using hx q

/-- Lift detection of divisibility by a regular element in a family of target rings
to detection of divisibility by any of its powers. -/
private lemma pow_dvd_of_forall_map_dvd {R : Type*} [CommRing R] {ι : Type*} {S : ι → Type*}
    [∀ i, CommRing (S i)] (f : ∀ i, R →+* S i) (t : R)
    (hreg : ∀ i, IsSMulRegular (S i) (f i t))
    (hdiv : ∀ x, (∀ i, f i t ∣ f i x) → t ∣ x) (n : ℕ) (x : R)
    (hx : ∀ i, (f i t) ^ n ∣ f i x) : t ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp only [pow_zero, one_dvd]
  | succ n ih =>
    obtain ⟨y, rfl⟩ := hdiv x (fun i => dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) (hx i))
    obtain ⟨z, hz⟩ := ih y (by
      intro i
      obtain ⟨z, hz⟩ := hx i
      rw [map_mul, pow_succ', mul_assoc] at hz
      exact ⟨z, hreg i hz⟩)
    exact ⟨z, by rw [hz, pow_succ', mul_assoc]⟩

private abbrev modDLocal (q : P.Ass) :=
  P.ALoc q ⧸ Ideal.span {algebraMap A (P.ALoc q) P.d}

private noncomputable def modDMap (q : P.Ass) : (A ⧸ Ideal.span {P.d}) →+* P.modDLocal q :=
  Ideal.quotientMap _ (algebraMap A (P.ALoc q)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton_self _)

private lemma p_dvd_modD_of_forall (x : A ⧸ Ideal.span {P.d})
    (hx : ∀ q : P.Ass, (p : P.modDLocal q) ∣ P.modDMap q x) : (p : A ⧸ Ideal.span {P.d}) ∣ x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_natCast (Ideal.Quotient.mk _) p, dvd_quot_mk_iff]
  apply P.mem_span_pair_of_forall
  intro q
  apply (dvd_quot_mk_iff ..).mp
  simpa only [modDMap, Ideal.quotientMap_mk, map_natCast] using hx q

private lemma p_regular_modDLocal (q : P.Ass) : IsSMulRegular (P.modDLocal q) (p : P.modDLocal q) := by
  let := P.flat_ALoc q
  simpa only [map_natCast] using regular_quot_of_flat (S := P.ALoc q) (p : A) P.d P.transversal

/-- Detect divisibility by `d` modulo `pⁿ` by testing divisibility by `pⁿ` modulo `d`. -/
private lemma d_dvd_of_forall (n : ℕ) (x : P.ModP n)
    (hx : ∀ q : P.Ass, P.modPMap n q (P.dModP n) ∣ P.modPMap n q x) : P.dModP n ∣ x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [dModP, dvd_quot_mk_iff, Set.pair_comm, ← dvd_quot_mk_iff, map_pow, map_natCast]
  apply pow_dvd_of_forall_map_dvd (P.modDMap) (p : A ⧸ Ideal.span {P.d})
  · intro q
    simpa only [map_natCast] using P.p_regular_modDLocal q
  · intro y hy
    exact P.p_dvd_modD_of_forall y (fun q => by simpa only [map_natCast] using hy q)
  · intro q
    simp only [modDMap, Ideal.quotientMap_mk, map_natCast]
    rw [← map_natCast (Ideal.Quotient.mk _) p, ← map_pow, dvd_quot_mk_iff,
      Set.pair_comm ((p : P.ALoc q) ^ n) (algebraMap A (P.ALoc q) P.d),
      ← dvd_quot_mk_iff]
    exact hx q

theorem modPMap_injective (n : ℕ) : Function.Injective (RingHom.pi (P.modPMap n)) := by
  let := P.regular
  let := P.complete
  let f := RingHom.pi (P.modPMap n)
  let K := RingHom.ker f
  have hd : P.d ∈ Ring.jacobson A := IsAdicComplete.le_jacobson (Ideal.span {(p : A), P.d})
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hj : Ideal.span {P.dModP n} ≤ Ring.jacobson (P.ModP n) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ring.le_comap_jacobson (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n})) hd
  -- Divide kernel elements by d. Local regularity keeps the quotient in the kernel.
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson _ K (IsNoetherian.noetherian _) _ hj
  intro x hx
  have hx' (q : P.Ass) : P.modPMap n q x = 0 := congrFun (RingHom.mem_ker.mp hx) q
  obtain ⟨y, rfl⟩ := P.d_dvd_of_forall n x (fun q => by rw [hx']; exact dvd_zero _)
  have hy : y ∈ K := by
    apply RingHom.mem_ker.mpr
    funext q
    have h := hx' q
    rw [map_mul] at h
    exact (P.isSMulRegular_d_ALocModP n q).right_eq_zero_of_smul h
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hy

theorem exists_eq_of_forall_mem_range (n : ℕ) (x : Localization.Away (P.dModP n))
    (hx : ∀ 𝔓 : P.Ass, etMap (P.dModP n) (P.ALocModP n) 𝔓 x ∈
      Set.range (locMap (P.dModP n) (P.ALocModP n) 𝔓)) :
    ∃ b : P.ModP n, algebraMap (P.ModP n) (Localization.Away (P.dModP n)) b = x := by
  let d := P.dModP n
  let T := P.ALocModP n
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj d x
  have hdiv (q : P.Ass) : (P.modPMap n q d) ^ k ∣ P.modPMap n q a := by
    obtain ⟨y, hy⟩ := hx q
    have h := congrArg (etMap d T q) ha
    have hcomm (b : P.ModP n) : etMap d T q (toLoc d b) = locMap d T q (P.modPMap n q b) :=
      RingHom.congr_fun (etMap_comp_algebraMap d T q) b
    change etMap d T q (x * (toLoc d d) ^ k) = etMap d T q (toLoc d a) at h
    rw [map_mul, map_pow, ← hy, hcomm, hcomm, ← map_pow, ← map_mul] at h
    obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (P.modPMap n q d) h
    have he := IsLeftRegular.pow l (P.isSMulRegular_d_ALocModP n q) hl
    exact ⟨y, he.symm.trans (mul_comm _ _)⟩
  obtain ⟨b, hb⟩ := pow_dvd_of_forall_map_dvd (P.modPMap n) d (P.isSMulRegular_d_ALocModP n)
    (P.d_dvd_of_forall n) k a hdiv
  refine ⟨b, (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away d) d k).mul_right_cancel ?_⟩
  rw [ha, hb, map_mul, map_pow, mul_comm]

end PrimitivePurity.OrientedTransversalRegularPrism
