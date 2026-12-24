import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nakayama

/-!
# A principal-adic flatness criterion for the completed charts

We use Artin–Rees on the image of a row over the source. A relation modulo a
sufficiently high power can be corrected modulo p to an exact relation.
Nakayama on the target then gives the equational criterion for flatness.
-/

noncomputable section

namespace PrimitivePurity.CompletedAway

open scoped Pointwise

variable {R S : Type*} [CommRing R] [CommRing S]

private abbrev powIdeal (R : Type*) [CommRing R] (p n : ℕ) := Ideal.span {(p : R) ^ n}

/-- The induced homomorphism modulo the same natural-number power on both sides. -/
def mapModPow (f : R →+* S) (p n : ℕ) : R ⧸ powIdeal R p n →+* S ⧸ powIdeal S p n :=
  Ideal.quotientMap _ f (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, map_natCast]
    exact Ideal.mem_span_singleton_self _)

private lemma correctRelation [IsNoetherianRing R] {r : ℕ} (p : ℕ) (a : Fin r → R) :
    ∃ n > 0, ∀ v : Fin r → R, (p : R) ^ n ∣ ∑ i, v i * a i →
      ∃ w : Fin r → R, (∑ i, w i * a i) = 0 ∧ ∀ i, (p : R) ∣ v i - w i := by
  let F := Fintype.linearCombination R a
  let I := Ideal.span {(p : R)}
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul F.range
  refine ⟨k + 1, Nat.succ_pos _, fun v hv => ?_⟩
  have h : F v ∈ I ^ (k + 1) • ⊤ ⊓ F.range := by
    refine ⟨?_, ⟨v, rfl⟩⟩
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr hv
  rw [hk _ (Nat.le_succ k), show k.succ - k = 1 by omega, pow_one,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨_, ⟨_, u, rfl⟩, hu⟩ := h
  refine ⟨v - (p : R) • u, ?_, fun i => ⟨u i, by simp [Pi.sub_apply]⟩⟩
  change F (v - (p : R) • u) = 0
  rw [map_sub, map_smul, hu, sub_self]

private lemma sum_map_mul (φ : R →+* S) {r : ℕ} (x a : Fin r → R) :
    (∑ i, φ (x i) * φ (a i)) = φ (∑ i, x i * a i) := by simp only [map_sum, map_mul]

/-- Flatness from flat reductions modulo every positive power, for Noetherian rings
with p in the target Jacobson radical and regular on the target. -/
theorem flat_of_flat_modPow [IsNoetherianRing R] [IsNoetherianRing S] (φ : R →+* S) (p : ℕ)
    (hjac : Ideal.span {(p : S)} ≤ Ring.jacobson S) (hreg : IsSMulRegular S (p : S))
    (hflat : ∀ n > 0, (mapModPow φ p n).Flat) : φ.Flat := by
  classical
  let := φ.toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro r a x hx
  let F := Fintype.linearCombination R a
  let G := Fintype.linearCombination S (fun i => φ (a i))
  obtain ⟨l, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian F.ker)
  let cols (j : Fin l) (i : Fin r) := φ (b j i)
  let W := Submodule.span S (Set.range cols)
  have hcol (j : Fin l) : F (b j) = 0 :=
    (hb ▸ Submodule.subset_span (Set.mem_range_self j) : b j ∈ F.ker)
  have hWG : W ≤ G.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change (∑ i, φ (b j i) * φ (a i)) = 0
    exact (sum_map_mul φ _ _).trans ((congrArg φ (hcol j)).trans (map_zero φ))
  have hW (w : Fin r → R) (hw : F w = 0) : (fun i => φ (w i)) ∈ W := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (show w ∈ Submodule.span R (Set.range b) by rw [hb]; exact hw)
    apply (Submodule.mem_span_range_iff_exists_fun S).mpr
    exact ⟨fun j => φ (c j), funext fun i => by
      simpa [cols, Finset.sum_apply, Pi.smul_apply] using congrArg φ (congrFun hc i)⟩
  obtain ⟨n, hn, hcorr⟩ := correctRelation p a
  let π := Ideal.Quotient.mk (powIdeal R p n)
  let σ := Ideal.Quotient.mk (powIdeal S p n)
  let ψ := mapModPow φ p n
  let := ψ.toAlgebra
  have : Module.Flat (R ⧸ powIdeal R p n) (S ⧸ powIdeal S p n) := hflat n hn
  have hψ (y : R) : ψ (π y) = σ (φ y) := rfl
  have hGW : G.ker ≤ W := by
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _) hjac
    intro v hv
    have hsum : ∑ i, π (a i) • σ (v i) = 0 := by
      change (∑ i, ψ (π (a i)) * σ (v i)) = 0
      calc
        _ = ∑ i, σ (v i * φ (a i)) := Finset.sum_congr rfl fun i _ => by
          rw [hψ, map_mul, mul_comm]
        _ = σ (G v) := (map_sum σ _ _).symm
        _ = 0 := (congrArg σ (show G v = 0 from hv)).trans (map_zero σ)
    obtain ⟨k, c, t, hrep, hrel⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hsum
    choose u hu using fun i j => (Ideal.Quotient.mk_surjective (c i j) : ∃ z, π z = c i j)
    choose s hs using fun j => (Ideal.Quotient.mk_surjective (t j) : ∃ z, σ z = t j)
    have happrox (j : Fin k) : (p : R) ^ n ∣ ∑ i, u i j * a i := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_sum, map_mul, hu, mul_comm (c _ _) _] using hrel j
    choose w hw hdiv using fun j => hcorr (fun i => u i j) (happrox j)
    let z : Fin r → S := ∑ j, s j • (fun i => φ (w j i))
    have hz : z ∈ W := W.sum_mem fun j _ => W.smul_mem _ (hW _ (hw j))
    have hdiff (i : Fin r) : (p : S) ∣ v i - z i := by
      let z' := ∑ j, φ (u i j) * s j
      have h1 : (p : S) ^ n ∣ v i - z' := by
        apply Ideal.mem_span_singleton.mp
        apply Ideal.Quotient.eq.mp
        change σ (v i) = σ z'
        rw [show σ z' = ∑ j, ψ (π (u i j)) * σ (s j) by simp only [z', map_sum, map_mul, hψ]]
        refine (hrep i).trans (Finset.sum_congr rfl fun j _ => ?_)
        change ψ (c i j) * t j = ψ (π (u i j)) * σ (s j)
        rw [hu i j, hs j]
      have h2 : (p : S) ∣ z' - z i := by
        change (p : S) ∣ (∑ j, φ (u i j) * s j) - (∑ j, s j • (fun i => φ (w j i))) i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (s _) _,
          ← Finset.sum_sub_distrib, ← sub_mul, ← map_sub]
        exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left
          (by simpa only [map_natCast] using map_dvd φ (hdiv j i)) _
      simpa only [sub_add_sub_cancel] using dvd_add ((dvd_pow_self (p : S) hn.ne').trans h1) h2
    choose y hy using hdiff
    have hvz : v - z = (p : S) • y := funext hy
    have hyker : y ∈ G.ker := by
      apply hreg.right_eq_zero_of_smul
      rw [← G.map_smul, ← hvz, map_sub, show G v = 0 from hv, show G z = 0 from hWG hz, sub_self]
    exact Submodule.mem_sup.mpr ⟨z, hz, (p : S) • y,
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hyker, by rw [← hvz, add_sub_cancel]⟩
  have hxG : x ∈ G.ker := by
    change (∑ i, x i * φ (a i)) = 0
    simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm] using hx
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp (hGW hxG)
  refine ⟨l, fun i j => b j i, y, fun i => ?_, fun j => ?_⟩
  · change x i = ∑ j, φ (b j i) * y j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, mul_comm (y _) _]
      using (congrFun hy i).symm
  · simpa only [F, Fintype.linearCombination_apply, smul_eq_mul, mul_comm] using hcol j

end PrimitivePurity.CompletedAway
