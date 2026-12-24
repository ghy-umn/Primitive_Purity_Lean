import PrimitivePurity.Proofs.FiniteLevel
import PrimitivePurity.Defs.CompletedFrobenius
import PrimitivePurity.Defs.Reflexive
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Theorem 3.23, Frobenius version with heights

Source: arXiv:2606.22637v1, Theorem 3.23 (`thm:primitive_purity_reduction`), `Ogus.tex`
lines 1915–1924, read with `𝒢^{(φ)} = 𝒢^φ` and `Coh^{(φ)}_refl = Coh^φ_refl`:

> Let `(A,I)` be a transversal regular prism, and let `n ∈ ℕ`. There is a natural fully faithful
> functor `𝒢^φ_{(A,I),n} → Coh^φ_refl(A/pⁿA)`. The functor preserves the Frobenius heights, and
> its composition with the tensor product functor `Coh^φ_refl(A/pⁿA) → 𝒢^φ_{(A,I),n}` is equal to
> the identity functor of `𝒢^φ_{(A,I),n}`.

The Frobenius endomorphisms are those induced by `φ_A` (`OrientedTransversalRegularPrism.frobData`;
the one on `A_{L_𝔭}` is characterized in `CompletedFrobenius.lean`). Formal reading: clauses 1–3 as
in the linear version (`Thm323.lean`), now for Frobenius modules and with `η` an isomorphism of
Frobenius tuples, plus

4. heights: for integers `a ≤ b`, if every `M_𝔭` of a tuple has Frobenius height in `[a, b]`
   (Def. 3.22, last sentence), then so does `F X` (Def. 3.1(3)).
-/

open CategoryTheory

namespace PrimitivePurity

universe u

/-- **Theorem 3.23 (Frobenius version, with heights).** -/
theorem primitivePurity_frobenius {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
    (P : OrientedTransversalRegularPrism p A) (n : ℕ) :
    (∀ M : WeakFrobMod (P.frobData n).φB (P.dModP n),
        IsReflexiveFrob (P.dModP n) (P.frobData n).φB M →
          IsFrobTuple (P.frobData n) ((baseChangeFrob (P.frobData n)).obj M)) ∧
    ∃ F : FrobTuple (P.frobData n) ⥤ CohReflFrob (P.dModP n) (P.frobData n).φB,
      F.Full ∧ F.Faithful ∧
      ∃ η : F ⋙ (IsReflexiveFrob (P.dModP n) (P.frobData n).φB).ι ⋙
          baseChangeFrob (P.frobData n) ≅ (IsFrobTuple (P.frobData n)).ι,
        (∀ X : FrobTuple (P.frobData n),
          Function.Injective (toInvert (P.dModP n) (F.obj X).obj.M ≫
              (ModuleCat.restrictScalars (toLoc (P.dModP n))).map (η.hom.app X).et.hom).hom ∧
          Set.range (toInvert (P.dModP n) (F.obj X).obj.M ≫
              (ModuleCat.restrictScalars (toLoc (P.dModP n))).map (η.hom.app X).et.hom).hom =
            intersectionSet (P.dModP n) (P.ALocModP n) X.obj.toWeakTuple) ∧
        ∀ (X : FrobTuple (P.frobData n)) (a b : ℤ), a ≤ b → X.HasHeight a b →
          HasHeight (P.frobData n).φB (P.dModP n) (F.obj X).obj a b := by
  exact PrimitivePurity.Proof.primitivePurity_frobenius P n

end PrimitivePurity
