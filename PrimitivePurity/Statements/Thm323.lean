import PrimitivePurity.Proofs.FiniteLevel
import PrimitivePurity.Defs.CompletedFrobenius
import PrimitivePurity.Defs.Reflexive
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Theorem 3.23, linear version

Source: arXiv:2606.22637v1, Theorem 3.23 (`thm:primitive_purity_reduction`), `Ogus.tex`
lines 1915–1924, read with `𝒢^{(φ)} = 𝒢` and `Coh^{(φ)}_refl = Coh_refl`:

> Let `(A,I)` be a transversal regular prism, and let `n ∈ ℕ`. There is a natural fully faithful
> functor `𝒢_{(A,I),n} → Coh_refl(A/pⁿA)`, [...] and its composition with the tensor product
> functor `Coh_refl(A/pⁿA) → 𝒢_{(A,I),n}` is equal to the identity functor of `𝒢_{(A,I),n}`.

Formal reading (deviations in `docs/DEVIATIONS.md`: V1 `I = (d)`; V2 no fixed base `W(k)`):
1. the tensor product functor maps `Coh_refl(A/pⁿ)` into `𝒢_{(A,I),n}` (implicit in the source);
2. there are a fully faithful `F : 𝒢 ⥤ Coh_refl` and a natural isomorphism
   `η : F ⋙ (tensor product) ≅ 𝟭` (V5: "equal to the identity" read as a natural isomorphism);
3. `F` is the intersection functor of the proof (lines 1927–1928, 1951; U1): for every tuple `X`,
   the canonical map `F X → (F X)[1/d] ≅ M_et`, whose second step is the étale component of `η_X`,
   is injective with image `M_et ∩ ∏ M_𝔭`.
-/

open CategoryTheory

namespace PrimitivePurity

universe u

/-- **Theorem 3.23 (linear version).** -/
theorem primitivePurity {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
    (P : OrientedTransversalRegularPrism p A) (n : ℕ) :
    (∀ M : ModuleCat.{u} (P.ModP n), IsReflexive (P.dModP n) M →
        IsTuple (P.dModP n) (P.ALocModP n) ((baseChange (P.dModP n) (P.ALocModP n)).obj M)) ∧
    ∃ F : Tuple (P.dModP n) (P.ALocModP n) ⥤ CohRefl (P.dModP n),
      F.Full ∧ F.Faithful ∧
      ∃ η : F ⋙ (IsReflexive (P.dModP n)).ι ⋙ baseChange (P.dModP n) (P.ALocModP n) ≅
          (IsTuple (P.dModP n) (P.ALocModP n)).ι,
        ∀ X : Tuple (P.dModP n) (P.ALocModP n),
          Function.Injective (toInvert (P.dModP n) (F.obj X).obj ≫
              (ModuleCat.restrictScalars (toLoc (P.dModP n))).map (η.hom.app X).et).hom ∧
          Set.range (toInvert (P.dModP n) (F.obj X).obj ≫
              (ModuleCat.restrictScalars (toLoc (P.dModP n))).map (η.hom.app X).et).hom =
            intersectionSet (P.dModP n) (P.ALocModP n) X.obj := by
  exact PrimitivePurity.Proof.primitivePurity P n

end PrimitivePurity
