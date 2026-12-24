import PrimitivePurity.Examples.BreuilKisin

/-!
# Finite Frobenius for the Breuil–Kisin prism

This prism satisfies the additional hypothesis V10 for Theorem 3.29
(`Ogus.tex`, lines 2135–2137).
-/

namespace PrimitivePurity.Examples

open PowerSeries

/-- Group the coefficients of a series according to their exponents modulo `p`. -/
private theorem sum_expand_mul_X_pow {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0)
    (f : PowerSeries R) :
    ∑ i : Fin p, expand p hp (PowerSeries.mk fun k => coeff (p * k + i) f) * X ^ (i : ℕ) = f := by
  ext n
  rw [map_sum]
  let r : Fin p := ⟨n % p, Nat.mod_lt n (Nat.pos_of_ne_zero hp)⟩
  rw [Finset.sum_eq_single r]
  · have hn : p * (n / p) + (r : ℕ) = n := Nat.div_add_mod n p
    conv_lhs => arg 1; rw [← hn]
    rw [coeff_mul_X_pow, coeff_expand_mul, coeff_mk, hn]
  · intro i _ hir
    rw [coeff_mul_X_pow']
    split_ifs with hi
    · apply coeff_expand_of_not_dvd
      rintro ⟨k, hk⟩
      have hn : n = p * k + i := by omega
      apply hir
      apply Fin.ext
      change (i : ℕ) = n % p
      rw [hn, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · rfl
  · simp

/-- The powers `1, X, …, X ^ (p - 1)` generate the series ring over its Frobenius. -/
theorem breuilKisin_φ_finite (p : ℕ) [Fact p.Prime] : (breuilKisin (p := p)).φ.Finite := by
  let : Algebra (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]) := (breuilKisin (p := p)).φ.toAlgebra
  let : Module (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]) := Algebra.toModule
  change Module.Finite (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p])
  apply Module.Finite.of_fg_top
  apply Submodule.fg_iff_exists_fin_generating_family.mpr
  refine ⟨p, fun i => (X : PowerSeries ℤ_[p]) ^ (i : ℕ), Submodule.eq_top_iff'.mpr ?_⟩
  intro f
  rw [← sum_expand_mul_X_pow p (Fact.out : p.Prime).ne_zero f]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ (PowerSeries.mk fun k => coeff (p * k + i) f)
    (Submodule.subset_span (Set.mem_range_self i))

example (p : ℕ) [Fact p.Prime] :
    Nonempty {P : OrientedTransversalRegularPrism p (PowerSeries ℤ_[p]) // P.φ.Finite} :=
  ⟨⟨breuilKisin, breuilKisin_φ_finite p⟩⟩

end PrimitivePurity.Examples
