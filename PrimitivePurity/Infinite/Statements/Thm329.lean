import PrimitivePurity.Proofs.InfiniteLevel
import PrimitivePurity.Infinite.Defs.Saturated
import PrimitivePurity.Infinite.Defs.Tuples
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Theorem 3.29, primitive purity at infinite level

Statement of Ogus.tex lines 2135–2148. The intersection
description is at lines 2161–2163 and the two comparison maps at lines 2221–2237.

Hypothesis `hφ` (the Frobenius `φ_A` is finite) is not in the source. The author added it
(deviation V10), because the printed proof has gaps at Steps 3 and 5 for an arbitrary prism (errata
E19, E20). Under this hypothesis the proof can be repaired, and the Lean proof does so.
-/

open CategoryTheory

namespace PrimitivePurity

universe u

/-- **Theorem 3.29, for finite `φ_A`.** A faithful height-preserving functor realizes a tuple as the
intersection in its étale component, with natural comparisons to the complete local pieces. -/
theorem primitivePurity_infinite {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
    (P : OrientedTransversalRegularPrism p A) (hφ : P.φ.Finite) :
    ∃ F : InfFrobTupleCat P ⥤ CohSatFrob P,
      F.Faithful ∧
      (∀ (X : InfFrobTupleCat P) (a b : ℤ), a ≤ b → X.HasHeight a b →
        HasHeight P.φ P.d (F.obj X).obj a b) ∧
      ∃ η : F ⋙ (IsSaturatedFrob P).ι ⋙ infEtBaseChange P ≅
          (IsInfFrobTuple P).ι ⋙ InfFrobTuple.etProjection P,
        (∀ X : InfFrobTupleCat P,
          Function.Injective (infEtComparison P (η.hom.app X)).hom ∧
          Set.range (infEtComparison P (η.hom.app X)).hom = infIntersectionSet X.obj) ∧
        ∀ q : P.Ass,
          ∃ ιq : F ⋙ (IsSaturatedFrob P).ι ⋙ infLocBaseChange P q ⟶
              (IsInfFrobTuple P).ι ⋙ InfFrobTuple.locProjection P q,
            ∀ X : InfFrobTupleCat P,
              Function.Injective (ιq.app X).hom ∧
              IsIso ((P.locOverlap q).map (ιq.app X)) ∧
              ((P.etOverlap q).map (η.hom.app X)).hom ≫ (X.obj.glue q).hom.hom =
                (infBaseChangeGlue P q).hom.app (F.obj X).obj.M ≫
                  ((P.locOverlap q).map (ιq.app X)).hom := by exact PrimitivePurity.Proof.primitivePurity_infinite P hφ

end PrimitivePurity
