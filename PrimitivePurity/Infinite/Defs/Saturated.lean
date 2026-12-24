import PrimitivePurity.Defs.Prism
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Saturated Frobenius modules

Saturation is the intersection condition in Definition 3.3(1), Ogus.tex line 1435.
-/

namespace PrimitivePurity

universe u v

/-- A finite module regular for both elements and equal to the intersection of its two
localizations inside the localization at their product. The two power conditions clear
the respective denominators. -/
def IsSaturatedModule (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (x y : R) : Prop :=
  let image := LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers (x * y)) M)
  Module.Finite R M ∧ IsSMulRegular M x ∧ IsSMulRegular M y ∧
    ∀ z : LocalizedModule (Submonoid.powers (x * y)) M,
      (∃ k : ℕ, x ^ k • z ∈ image) → (∃ l : ℕ, y ^ l • z ∈ image) → z ∈ image

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)

/-- Frobenius modules with saturated underlying module. -/
def IsSaturatedFrob : CategoryTheory.ObjectProperty (WeakFrobMod P.φ P.d) := fun X =>
  IsFrobenius P.φ P.d X ∧ IsSaturatedModule A X.M (p : A) P.d

/-- The full subcategory of saturated Frobenius modules over A. -/
abbrev CohSatFrob := (IsSaturatedFrob P).FullSubcategory

end PrimitivePurity
