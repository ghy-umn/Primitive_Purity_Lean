import PrimitivePurity.Proofs.Prism.FrobeniusFlat
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.NumberTheory.Basic

/-! Finite-level Frobenius facts for Ogus.tex, lines 2022 and 2032. -/

namespace PrimitivePurity.OrientedTransversalRegularPrism

universe u
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
  (P : OrientedTransversalRegularPrism p A)

/-- Modulo `p ^ n`, raising to `p ^ n` removes the error in the Frobenius lift. -/
theorem φModP_pow_eq (n : ℕ) (x : P.ModP n) :
    P.φModP n x ^ p ^ n = (x ^ p) ^ p ^ n := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [φModP, Ideal.quotientMap_mk, ← map_pow (Ideal.Quotient.mk _), ← map_pow (Ideal.Quotient.mk _),
    ← map_pow (Ideal.Quotient.mk _), Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  exact (pow_dvd_pow (p : A) (Nat.le_succ n)).trans
    (dvd_sub_pow_of_dvd_sub (P.frobenius_lift x) n)

/-- Every prime of the finite reduction is fixed by Frobenius pullback. -/
theorem φModP_faithfullyFlat (n : ℕ) : (P.φModP n).FaithfullyFlat := by
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨P.φModP_flat n, fun q ↦ ⟨q, ?_⟩⟩
  apply PrimeSpectrum.ext
  ext x
  change P.φModP n x ∈ q.asIdeal ↔ x ∈ q.asIdeal
  have hp := (Fact.out : p.Prime).pos
  have hs : 0 < p ^ n := pow_pos hp n
  have h (z : P.ModP n) {k : ℕ} (hk : 0 < k) : z ^ k ∈ q.asIdeal ↔ z ∈ q.asIdeal :=
    ⟨q.isPrime.mem_of_pow_mem _, fun hz ↦ q.asIdeal.pow_mem_of_mem hz _ hk⟩
  rw [← h _ hs, P.φModP_pow_eq, h _ hs, h _ hp]

end PrimitivePurity.OrientedTransversalRegularPrism
