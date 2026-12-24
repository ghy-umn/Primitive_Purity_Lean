import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Regular.SMul
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Frobenius modules (Definition 3.1, for noetherian `A`)

Source: H. Guo, *Ogus's conjecture on F-isocrystals*, arXiv:2606.22637v1,
Definition 3.1 (`def:Frobenius_mod`), `Ogus.tex` lines 1407–1421.

The source applies Definition 3.1 to a ring `A'` in `{A, A⟨1/I⟩, A/pⁿA, A/pⁿA[1/I]}` with the
Frobenius `φ` induced by the prism. Here it is stated once, for any commutative ring `R` with
an endomorphism `φ` and an element `d` (a generator of `I`; we only treat principal `I = (d)`):

* `M[1/I]` is `R[1/d] ⊗_R M` (`invert d`);
* `φ^*M[1/I]` is `R[1/d] ⊗_{R, φ} M` (`frobPullbackInvert φ d`), canonically isomorphic to
  `(R ⊗_{R, φ} M)[1/d]`;
* a weak Frobenius module is `(M, φ_M)` with `φ_M : φ^*M[1/I] → M[1/I]` an `R[1/d]`-linear map
  (Def. 3.1(1)); it is a Frobenius module if `φ_M` is an isomorphism (Def. 3.1(2));
* `φ_M(φ^*M)` is the image of `φ^*M → φ^*M[1/I] → M[1/I]`, i.e. the `R`-span of the elements
  `φ_M(1 ⊗ m)` (`frobImage`); Frobenius height in `[a, b]` (Def. 3.1(3)) asks `M` to be
  `d`-torsionfree and `d^b M ⊆ φ_M(φ^*M) ⊆ d^a M` inside `M[1/d]`.

`WeakFrobMod` is the ambient structure of raw pairs `(M, φ_M)`, with no finiteness condition; base
change is defined on it. Definition 3.1(1) requires `M` to be finitely generated when `A` is
noetherian, which is always the case in Theorems 3.23 and 3.29 (`A` is regular), so the source-facing notions
include finiteness: `IsWeakFrobenius` (Def. 3.1(1)), `IsFrobenius` (Def. 3.1(2)) and `HasHeight`
(Def. 3.1(3), only for Frobenius modules and `a ≤ b`).

Base change along a Frobenius-compatible ring map (`WeakFrobMod.baseChange`) is the "tensor
product" of Frobenius modules used in Definition 3.22 and Theorems 3.23 and 3.29.
-/

open CategoryTheory

namespace PrimitivePurity

universe u

section Defs

variable {R : Type u} [CommRing R] (φ : R →+* R) (d : R)

/-- `R → R[1/d]`. -/
noncomputable abbrev toLoc : R →+* Localization.Away d :=
  algebraMap R (Localization.Away d)

/-- `R →φ R → R[1/d]`; extending scalars along it is `M ↦ φ^*M[1/d]`. -/
noncomputable abbrev frobToLoc : R →+* Localization.Away d :=
  (toLoc d).comp φ

/-- `M ↦ M[1/d] = R[1/d] ⊗_R M`. -/
noncomputable abbrev invert : ModuleCat.{u} R ⥤ ModuleCat.{u} (Localization.Away d) :=
  ModuleCat.extendScalars (toLoc d)

/-- `M ↦ φ^*M[1/d] = R[1/d] ⊗_{R, φ} M`. -/
noncomputable abbrev frobPullbackInvert : ModuleCat.{u} R ⥤ ModuleCat.{u} (Localization.Away d) :=
  ModuleCat.extendScalars (frobToLoc φ d)

/-- The ambient pairs of Definition 3.1(1): an `R`-module `M` together with an `R[1/d]`-linear map
`φ_M : φ^*M[1/d] → M[1/d]`. No finiteness is imposed here; the weak Frobenius modules of the source
(finitely generated, since `A` is noetherian in Theorems 3.23 and 3.29) are the pairs with `IsWeakFrobenius`. -/
structure WeakFrobMod where
  /-- The underlying `R`-module. -/
  M : ModuleCat.{u} R
  /-- The Frobenius structure `φ_M : φ^*M[1/d] → M[1/d]`. -/
  frob : (frobPullbackInvert φ d).obj M ⟶ (invert d).obj M

namespace WeakFrobMod

variable {φ d}

/-- Morphisms of weak Frobenius modules: linear maps compatible with the Frobenius structures. -/
@[ext]
structure Hom (X Y : WeakFrobMod φ d) where
  /-- The underlying linear map. -/
  hom : X.M ⟶ Y.M
  comm : (frobPullbackInvert φ d).map hom ≫ Y.frob = X.frob ≫ (invert d).map hom

instance : Category (WeakFrobMod φ d) where
  Hom := Hom
  id X := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc,
      ← Functor.map_comp]⟩

@[simp] lemma id_hom (X : WeakFrobMod φ d) : (𝟙 X : X ⟶ X).hom = 𝟙 X.M := rfl

@[simp] lemma comp_hom {X Y Z : WeakFrobMod φ d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[ext] lemma hom_ext {X Y : WeakFrobMod φ d} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

end WeakFrobMod

/-- Definition 3.1(1), for noetherian `A` (as in Theorems 3.23 and 3.29): a weak Frobenius module is a pair
whose underlying module is finitely generated. -/
def IsWeakFrobenius : ObjectProperty (WeakFrobMod φ d) := fun X => Module.Finite R X.M

/-- Definition 3.1(2), for noetherian `A` (as in Theorems 3.23 and 3.29): a Frobenius module is a weak
Frobenius module (finitely generated) whose `φ_M` is an isomorphism. -/
def IsFrobenius : ObjectProperty (WeakFrobMod φ d) := fun X =>
  Module.Finite R X.M ∧ IsIso X.frob

/-- `m ↦ 1 ⊗ m`, `M → M[1/d]`. -/
noncomputable abbrev toInvert (M : ModuleCat.{u} R) :
    M ⟶ (ModuleCat.restrictScalars (toLoc d)).obj ((invert d).obj M) :=
  (ModuleCat.extendRestrictScalarsAdj (toLoc d)).unit.app M

/-- `φ_M(φ^*M) ⊆ M[1/d]`: the `R`-submodule spanned by the elements `φ_M(1 ⊗ m)`, which is the
image of `φ^*M → φ^*M[1/d] → M[1/d]`. -/
noncomputable def frobImage (X : WeakFrobMod φ d) :
    Submodule R ((ModuleCat.restrictScalars (toLoc d)).obj ((invert d).obj X.M)) :=
  Submodule.span R (Set.range fun m : X.M =>
    X.frob ((ModuleCat.extendRestrictScalarsAdj (frobToLoc φ d)).unit.app X.M m))

/-- The image of `d` in `R[1/d]`, as a unit. -/
noncomputable def dUnit : (Localization.Away d)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit d).unit

/-- Definition 3.1(3): for integers `a ≤ b`, a `d`-torsionfree Frobenius module `X` has Frobenius
height in `[a, b]` if `d^b M ⊆ φ_M(φ^*M) ⊆ d^a M` as `R`-submodules of `M[1/d]`. -/
def HasHeight (X : WeakFrobMod φ d) (a b : ℤ) : Prop :=
  a ≤ b ∧ IsFrobenius φ d X ∧ IsSMulRegular X.M d ∧
    (∀ m : X.M, ((dUnit d ^ b : (Localization.Away d)ˣ) : Localization.Away d) •
        (toInvert d X.M m : (invert d).obj X.M) ∈ frobImage φ d X) ∧
    ∀ x ∈ frobImage φ d X, ∃ m : X.M,
      (x : (invert d).obj X.M) =
        ((dUnit d ^ a : (Localization.Away d)ˣ) : Localization.Away d) •
          (toInvert d X.M m : (invert d).obj X.M)

end Defs

/-! ### Base change along a Frobenius-compatible ring map -/

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* R} {d : R} {ψ : S →+* S} {e : S}
  (f : R →+* S) (hf : f.comp φ = ψ.comp f) (he : f d = e)

/-- `R[1/d] → S[1/e]` induced by `f`, when `f d = e`. -/
noncomputable def locHom : Localization.Away d →+* Localization.Away e :=
  Localization.awayLift ((toLoc e).comp f) d (by
    rw [RingHom.comp_apply, he]; exact IsLocalization.Away.algebraMap_isUnit e)

lemma locHom_comp_toLoc : (locHom f he).comp (toLoc d) = (toLoc e).comp f := by
  rw [locHom, Localization.awayLift, IsLocalization.Away.lift_comp]

include hf in
lemma locHom_comp_frobToLoc :
    (locHom f he).comp (frobToLoc φ d) = (frobToLoc ψ e).comp f := by
  rw [frobToLoc, frobToLoc, ← RingHom.comp_assoc, locHom_comp_toLoc, RingHom.comp_assoc, hf,
    RingHom.comp_assoc]

/-- `φ^*(S ⊗_R M)[1/e] ≅ S[1/e] ⊗_{R[1/d]} φ^*M[1/d]`, natural in `M`. -/
noncomputable def baseChangeFrobIso :
    ModuleCat.extendScalars.{u, u, u} f ⋙ frobPullbackInvert ψ e ≅
      frobPullbackInvert φ d ⋙ ModuleCat.extendScalars.{u, u, u} (locHom f he) :=
  (ModuleCat.extendScalarsComp _ _).symm ≪≫
    eqToIso (by rw [locHom_comp_frobToLoc f hf he]) ≪≫ ModuleCat.extendScalarsComp _ _

/-- `S[1/e] ⊗_{R[1/d]} M[1/d] ≅ (S ⊗_R M)[1/e]`, natural in `M`. -/
noncomputable def baseChangeInvertIso :
    invert d ⋙ ModuleCat.extendScalars.{u, u, u} (locHom f he) ≅
      ModuleCat.extendScalars.{u, u, u} f ⋙ invert e :=
  (ModuleCat.extendScalarsComp _ _).symm ≪≫
    eqToIso (by rw [locHom_comp_toLoc f he]) ≪≫ ModuleCat.extendScalarsComp _ _

/-- Base change of weak Frobenius modules along `f : (R, φ, d) → (S, ψ, e)`:
`(M, φ_M) ↦ (S ⊗_R M, S[1/e] ⊗ φ_M)`. -/
noncomputable def WeakFrobMod.baseChange : WeakFrobMod φ d ⥤ WeakFrobMod ψ e where
  obj X :=
    { M := (ModuleCat.extendScalars f).obj X.M
      frob := (baseChangeFrobIso f hf he).hom.app X.M ≫
        (ModuleCat.extendScalars (locHom f he)).map X.frob ≫
        (baseChangeInvertIso f he).hom.app X.M }
  map {X Y} g :=
    { hom := (ModuleCat.extendScalars f).map g.hom
      comm := by
        have h₁ := (baseChangeFrobIso f hf he).hom.naturality g.hom
        have h₂ := (baseChangeInvertIso f he).hom.naturality g.hom
        simp only [Functor.comp_map] at h₁ h₂
        rw [reassoc_of% h₁, ← Functor.map_comp_assoc, g.comm, Functor.map_comp_assoc, h₂]
        simp only [Category.assoc] }
  map_id X := by ext1; simp
  map_comp f g := by ext1; simp

end BaseChange

end PrimitivePurity
