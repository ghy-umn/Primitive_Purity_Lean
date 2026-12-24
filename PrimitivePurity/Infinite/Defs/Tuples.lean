import PrimitivePurity.Infinite.Defs.Completion

/-!
# Frobenius tuples at infinite level

Definition 3.22 (Ogus.tex lines 1897–1913), using the p-completed
étale and overlap rings. The intersection occurs at lines 2161–2163.
-/

noncomputable section

open CategoryTheory

namespace PrimitivePurity

universe u

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)

namespace OrientedTransversalRegularPrism

/-- Extend the étale component to a completed overlap. -/
def etOverlap (q : P.Ass) :
    WeakFrobMod P.φEt P.dEt ⥤ WeakFrobMod (P.φLocEt q) (P.dLocEt q) :=
  WeakFrobMod.baseChange (P.etToLocEt q) (P.etToLocEt_comp_φEt q) (P.etToLocEt_d q)

/-- Extend the complete local component to the same overlap. -/
def locOverlap (q : P.Ass) :
    WeakFrobMod (P.φALoc q) (algebraMap A (P.ALoc q) P.d) ⥤
      WeakFrobMod (P.φLocEt q) (P.dLocEt q) :=
  WeakFrobMod.baseChange (P.locToLocEt q) (P.locToLocEt_comp_φALoc q) (P.locToLocEt_d q)

end OrientedTransversalRegularPrism

/-- Raw tuples glued by isomorphisms of weak Frobenius modules. -/
structure InfFrobTuple where
  et : WeakFrobMod P.φEt P.dEt
  loc : (q : P.Ass) → WeakFrobMod (P.φALoc q) (algebraMap A (P.ALoc q) P.d)
  glue : ∀ q, (P.etOverlap q).obj et ≅ (P.locOverlap q).obj (loc q)

namespace InfFrobTuple

variable {P}

/-- A morphism of tuples commutes with each gluing isomorphism. -/
@[ext]
structure Hom (X Y : InfFrobTuple P) where
  et : X.et ⟶ Y.et
  loc : ∀ q, X.loc q ⟶ Y.loc q
  comm : ∀ q, (P.etOverlap q).map et ≫ (Y.glue q).hom =
    (X.glue q).hom ≫ (P.locOverlap q).map (loc q)

instance : Category (InfFrobTuple P) where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ => 𝟙 _, fun q => by
    rw [(P.etOverlap q).map_id, (P.locOverlap q).map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.et ≫ g.et, fun q => f.loc q ≫ g.loc q, fun q => by
    rw [(P.etOverlap q).map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc,
      ← (P.locOverlap q).map_comp]⟩

variable (P)

/-- Projection onto the étale Frobenius module. -/
def etProjection : InfFrobTuple P ⥤ WeakFrobMod P.φEt P.dEt where
  obj X := X.et
  map f := f.et

/-- Projection onto the Frobenius module at an associated prime. -/
def locProjection (q : P.Ass) :
    InfFrobTuple P ⥤ WeakFrobMod (P.φALoc q) (algebraMap A (P.ALoc q) P.d) where
  obj X := X.loc q
  map f := f.loc q

end InfFrobTuple

/-- Each component is a finite projective Frobenius module. -/
def IsInfFrobTuple : ObjectProperty (InfFrobTuple P) := fun X =>
  (Module.Finite P.AEt X.et.M ∧ Module.Projective P.AEt X.et.M ∧
    IsFrobenius P.φEt P.dEt X.et) ∧ ∀ q,
      Module.Finite (P.ALoc q) (X.loc q).M ∧ Module.Projective (P.ALoc q) (X.loc q).M ∧
        IsFrobenius (P.φALoc q) (algebraMap A (P.ALoc q) P.d) (X.loc q)

/-- The infinite-level tuple category of Definition 3.22. -/
abbrev InfFrobTupleCat := (IsInfFrobTuple P).FullSubcategory

/-- A tuple has height in the interval `[a, b]` (so `a ≤ b`) when every complete local component does
(Definition 3.22, 1910; as for `FrobTuple.HasHeight`, the order of the endpoints is part of the predicate). -/
def InfFrobTupleCat.HasHeight {P : OrientedTransversalRegularPrism p A} (X : InfFrobTupleCat P)
    (a b : ℤ) : Prop :=
  a ≤ b ∧ ∀ q, PrimitivePurity.HasHeight (P.φALoc q) (algebraMap A (P.ALoc q) P.d) (X.obj.loc q) a b

/-- The inverse image in the étale component of the product of the local images. -/
def infIntersectionSet {P : OrientedTransversalRegularPrism p A} (X : InfFrobTuple P) : Set X.et.M :=
  {e | ∀ q, ∃ x : (X.loc q).M,
    (X.glue q).hom.hom ((ModuleCat.extendRestrictScalarsAdj (P.etToLocEt q)).unit.app X.et.M e) =
      (ModuleCat.extendRestrictScalarsAdj (P.locToLocEt q)).unit.app (X.loc q).M x}

/-- Tensor a Frobenius module over A with the completed étale ring. -/
noncomputable def infEtBaseChange :
    WeakFrobMod P.φ P.d ⥤ WeakFrobMod P.φEt P.dEt :=
  WeakFrobMod.baseChange (algebraMap A P.AEt) P.algebraMap_comp_φEt rfl

/-- Tensor a Frobenius module over A with a complete local ring. -/
noncomputable def infLocBaseChange (q : P.Ass) :
    WeakFrobMod P.φ P.d ⥤ WeakFrobMod (P.φALoc q) (algebraMap A (P.ALoc q) P.d) :=
  WeakFrobMod.baseChange (algebraMap A (P.ALoc q))
    (RingHom.ext fun x => (P.φALoc_algebraMap q x).symm) rfl

/-- The canonical A-linear comparison with the étale piece, obtained by adjunction. -/
noncomputable def infEtComparison {M : WeakFrobMod P.φ P.d} {E : WeakFrobMod P.φEt P.dEt}
    (f : (infEtBaseChange P).obj M ⟶ E) :
    M.M ⟶ (ModuleCat.restrictScalars (algebraMap A P.AEt)).obj E.M :=
  (ModuleCat.extendRestrictScalarsAdj (algebraMap A P.AEt)).unit.app M.M ≫
    (ModuleCat.restrictScalars (algebraMap A P.AEt)).map f.hom

/-- The canonical identification of the two iterated scalar extensions to the overlap. -/
noncomputable def infBaseChangeGlue (q : P.Ass) :
    ModuleCat.extendScalars.{u, u, u} (algebraMap A P.AEt) ⋙
        ModuleCat.extendScalars (P.etToLocEt q) ≅
      ModuleCat.extendScalars (algebraMap A (P.ALoc q)) ⋙
        ModuleCat.extendScalars (P.locToLocEt q) :=
  (ModuleCat.extendScalarsComp _ _).symm ≪≫
    eqToIso (congrArg (fun f => ModuleCat.extendScalars.{u, u, u} f)
      (P.etToLocEt_comp_algebraMap q)) ≪≫ ModuleCat.extendScalarsComp _ _

end PrimitivePurity
