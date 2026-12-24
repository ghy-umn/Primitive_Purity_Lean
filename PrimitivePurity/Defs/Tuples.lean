import PrimitivePurity.Defs.FrobeniusModule
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The categories `𝒢_{(A,I),n}` and `𝒢^φ_{(A,I),n}` (Definition 3.22)

Source: arXiv:2606.22637v1, Definition 3.22 (`def:extendable_tuples`), `Ogus.tex` lines
1897–1913. Objects are tuples `(M_et; (M_𝔭, α_𝔭)_𝔭)` with

* `M_et` a finite projective (Frobenius) module over `A⟨1/I⟩/pⁿ`;
* `M_𝔭` a finite projective (Frobenius) module over `A_{L_𝔭}/pⁿ`;
* `α_𝔭 : M_et ⊗ A_{L_𝔭}⟨1/I⟩ ≅ M_𝔭 ⊗ A_{L_𝔭}⟨1/I⟩` an isomorphism of (Frobenius) modules over
  `A_{L_𝔭}⟨1/I⟩/pⁿ` (the source's `M_{L_𝔭}` here is a typo for `M_𝔭`, erratum E4);

morphisms are maps of tuples compatible with the linear (and Frobenius) structures.

Stated for a commutative ring `B` (playing `A/pⁿA`), `d ∈ B` (a generator of `I`), and a family
of `B`-algebras `T i` (playing `A_{L_𝔭}/pⁿ`). For finite `n`, `A⟨1/I⟩/pⁿ = (A/pⁿ)[1/d]` and
`A_{L_𝔭}⟨1/I⟩/pⁿ = (A_{L_𝔭}/pⁿ)[1/d]` (deviation V3), so `M_et` lives over `B[1/d]` and `α_i`
over `T i[1/d]`.

This file treats finite `n`; `n = ∞` (Theorem 3.29) is in `Infinite/Defs/Tuples.lean`.

In `𝒢^φ`, `α_𝔭` is an isomorphism *of Frobenius modules*: already a weak Frobenius tuple
(`WeakFrobTuple`) carries each `α_i` as an isomorphism of weak Frobenius modules
`M_et ⊗ T i[1/d] ≅ M_i ⊗ T i[1/d]` over `T i[1/d]` (decided by the author), and
`𝒢^φ` (`FrobTuple`) is the full subcategory of weak Frobenius tuples whose pieces are finite
projective Frobenius modules (`IsFrobTuple`). The tensor product functor `baseChangeFrob` is in
`BaseChangeFrob.lean`.
-/

open CategoryTheory

namespace PrimitivePurity

universe u

variable {B : Type u} [CommRing B] (d : B)
variable {ι : Type u} (T : ι → Type u) [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)]

/-! ### Rings -/

/-- `T i [1/d]`. -/
abbrev TInvD (i : ι) : Type u := Localization.Away (algebraMap B (T i) d)

/-- `B[1/d] → T i [1/d]`. -/
noncomputable abbrev etMap (i : ι) : Localization.Away d →+* TInvD d T i :=
  Localization.awayMap (algebraMap B (T i)) d

/-- `T i → T i [1/d]`. -/
noncomputable abbrev locMap (i : ι) : T i →+* TInvD d T i :=
  algebraMap (T i) (TInvD d T i)

/-- The two composites `B → B[1/d] → T i[1/d]` and `B → T i → T i[1/d]` agree. -/
lemma etMap_comp_algebraMap (i : ι) :
    (etMap d T i).comp (algebraMap B (Localization.Away d)) =
      (locMap d T i).comp (algebraMap B (T i)) := by
  ext b
  simp [etMap, locMap, Localization.awayMap, IsLocalization.Away.map]

lemma etMap_d (i : ι) :
    etMap d T i (toLoc d d) = locMap d T i (algebraMap B (T i) d) :=
  RingHom.congr_fun (etMap_comp_algebraMap d T i) d

/-! ### The linear category `𝒢` -/

/-- A tuple `(M_et; (M_i, α_i))` with no finiteness conditions. -/
structure WeakTuple where
  /-- `M_et`, a module over `B[1/d]`. -/
  et : ModuleCat.{u} (Localization.Away d)
  /-- `M_i`, a module over `T i`. -/
  loc : (i : ι) → ModuleCat.{u} (T i)
  /-- `α_i : M_et ⊗ T i[1/d] ≅ M_i ⊗ T i[1/d]`. -/
  glue : (i : ι) →
    (ModuleCat.extendScalars (etMap d T i)).obj et ≅
      (ModuleCat.extendScalars (locMap d T i)).obj (loc i)

namespace WeakTuple

variable {d T}

/-- Morphisms of tuples: compatible linear maps. -/
@[ext]
structure Hom (X Y : WeakTuple d T) where
  et : X.et ⟶ Y.et
  loc : (i : ι) → X.loc i ⟶ Y.loc i
  comm : ∀ i, (ModuleCat.extendScalars (etMap d T i)).map et ≫ (Y.glue i).hom =
    (X.glue i).hom ≫ (ModuleCat.extendScalars (locMap d T i)).map (loc i)

instance : Category (WeakTuple d T) where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ => 𝟙 _, by intro i; simp⟩
  comp f g := ⟨f.et ≫ g.et, fun i => f.loc i ≫ g.loc i, by
    intro i
    rw [Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc,
      ← Functor.map_comp]⟩

@[simp] lemma id_et (X : WeakTuple d T) : (𝟙 X : X ⟶ X).et = 𝟙 X.et := rfl
@[simp] lemma id_loc (X : WeakTuple d T) (i : ι) : (𝟙 X : X ⟶ X).loc i = 𝟙 (X.loc i) := rfl
@[simp] lemma comp_et {X Y Z : WeakTuple d T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).et = f.et ≫ g.et := rfl
@[simp] lemma comp_loc {X Y Z : WeakTuple d T} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ι) :
    (f ≫ g).loc i = f.loc i ≫ g.loc i := rfl

@[ext] lemma hom_ext {X Y : WeakTuple d T} {f g : X ⟶ Y} (h₁ : f.et = g.et)
    (h₂ : ∀ i, f.loc i = g.loc i) : f = g :=
  Hom.ext h₁ (funext h₂)

end WeakTuple

/-- Definition 3.22: `M_et` finite projective over `B[1/d]`, each `M_i` finite projective over
`T i`. -/
def IsTuple : ObjectProperty (WeakTuple d T) := fun X =>
  (Module.Finite (Localization.Away d) X.et ∧ Module.Projective (Localization.Away d) X.et) ∧
    ∀ i, Module.Finite (T i) (X.loc i) ∧ Module.Projective (T i) (X.loc i)

/-- The category `𝒢_{(A,I),n}`. -/
abbrev Tuple := (IsTuple d T).FullSubcategory

/-- The canonical isomorphism `(M ⊗ B[1/d]) ⊗ T i[1/d] ≅ (M ⊗ T i) ⊗ T i[1/d]`, natural in `M`. -/
noncomputable def baseChangeGlue (i : ι) :
    ModuleCat.extendScalars.{u, u, u} (algebraMap B (Localization.Away d)) ⋙
        ModuleCat.extendScalars.{u, u, u} (etMap d T i) ≅
      ModuleCat.extendScalars.{u, u, u} (algebraMap B (T i)) ⋙
        ModuleCat.extendScalars.{u, u, u} (locMap d T i) :=
  (ModuleCat.extendScalarsComp _ _).symm ≪≫
    eqToIso (by rw [etMap_comp_algebraMap]) ≪≫ ModuleCat.extendScalarsComp _ _

/-- The tensor product functor `M ↦ (M ⊗ B[1/d]; M ⊗ T i, canonical α)`. -/
noncomputable def baseChange : ModuleCat.{u} B ⥤ WeakTuple d T where
  obj M :=
    { et := (ModuleCat.extendScalars (algebraMap B (Localization.Away d))).obj M
      loc := fun i => (ModuleCat.extendScalars (algebraMap B (T i))).obj M
      glue := fun i => (baseChangeGlue d T i).app M }
  map φ :=
    { et := (ModuleCat.extendScalars (algebraMap B (Localization.Away d))).map φ
      loc := fun i => (ModuleCat.extendScalars (algebraMap B (T i))).map φ
      comm := fun i => (baseChangeGlue d T i).hom.naturality φ }
  map_id M := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The set `M_et ∩ ∏ M_i` of the proof of Theorem 3.23 (lines 1927–1928): the `m ∈ M_et` such
that for every `i`, `α_i(m ⊗ 1)` lies in the image of `M_i → M_i ⊗ T i[1/d]`. This is the inverse
image of `∏ M_i` in `M_et`; it is an intersection of submodules of a common module when the maps
`M_et → ∏ M_i[1/d]` and `M_i → M_i[1/d]` are injective, as they are for the tuples of
Theorem 3.23 (line 1928), but not for arbitrary weak tuples. -/
def intersectionSet (X : WeakTuple d T) : Set X.et :=
  {m | ∀ i, ∃ x : X.loc i,
    (X.glue i).hom.hom ((ModuleCat.extendRestrictScalarsAdj (etMap d T i)).unit.app X.et m) =
      (ModuleCat.extendRestrictScalarsAdj (locMap d T i)).unit.app (X.loc i) x}

/-! ### The Frobenius category `𝒢^φ` -/

/-- Frobenius endomorphisms of `B`, `T i`, `B[1/d]`, `T i[1/d]`, compatible with all the
structure maps. (For a prism they are induced by `φ_A`; see `Defs/Prism.lean`.) -/
structure FrobData where
  /-- Frobenius on `B`. -/
  φB : B →+* B
  /-- Frobenius on `T i`. -/
  φT : ∀ i, T i →+* T i
  /-- Frobenius on `B[1/d]`. -/
  φet : Localization.Away d →+* Localization.Away d
  /-- Frobenius on `T i[1/d]`. -/
  φTet : ∀ i, TInvD d T i →+* TInvD d T i
  toLoc_comp : (toLoc d).comp φB = φet.comp (toLoc d)
  algebraMap_comp : ∀ i, (algebraMap B (T i)).comp φB = (φT i).comp (algebraMap B (T i))
  etMap_comp : ∀ i, (etMap d T i).comp φet = (φTet i).comp (etMap d T i)
  locMap_comp : ∀ i, (locMap d T i).comp (φT i) = (φTet i).comp (locMap d T i)

variable {d T} (F : FrobData d T)

/-- Base change `M_et ↦ M_et ⊗ T i[1/d]` of weak Frobenius modules. -/
noncomputable abbrev etBaseChange (i : ι) :
    WeakFrobMod F.φet (toLoc d d) ⥤
      WeakFrobMod (F.φTet i) (locMap d T i (algebraMap B (T i) d)) :=
  WeakFrobMod.baseChange (etMap d T i) (F.etMap_comp i) (etMap_d d T i)

/-- Base change `M_i ↦ M_i ⊗ T i[1/d]` of weak Frobenius modules. -/
noncomputable abbrev locBaseChange (i : ι) :
    WeakFrobMod (F.φT i) (algebraMap B (T i) d) ⥤
      WeakFrobMod (F.φTet i) (locMap d T i (algebraMap B (T i) d)) :=
  WeakFrobMod.baseChange (locMap d T i) (F.locMap_comp i) rfl

/-! The object and morphism parts of `etBaseChange` and `locBaseChange`, as plain definitions.
They are what the tuples below use: Lean's kernel compares the arguments of a plain definition
before unfolding it, whereas `Functor.obj` (a projection) makes it unfold the whole base change. -/

/-- `M ↦ M ⊗ T i[1/d]` on weak Frobenius modules over `B[1/d]`. -/
noncomputable def etBaseChangeObj (i : ι) (X : WeakFrobMod F.φet (toLoc d d)) :
    WeakFrobMod (F.φTet i) (locMap d T i (algebraMap B (T i) d)) :=
  (etBaseChange F i).obj X

/-- `f ↦ f ⊗ T i[1/d]`. -/
noncomputable def etBaseChangeMap (i : ι) {X Y : WeakFrobMod F.φet (toLoc d d)} (f : X ⟶ Y) :
    etBaseChangeObj F i X ⟶ etBaseChangeObj F i Y :=
  (etBaseChange F i).map f

/-- `M ↦ M ⊗ T i[1/d]` on weak Frobenius modules over `T i`. -/
noncomputable def locBaseChangeObj (i : ι) (X : WeakFrobMod (F.φT i) (algebraMap B (T i) d)) :
    WeakFrobMod (F.φTet i) (locMap d T i (algebraMap B (T i) d)) :=
  (locBaseChange F i).obj X

/-- `f ↦ f ⊗ T i[1/d]`. -/
noncomputable def locBaseChangeMap (i : ι) {X Y : WeakFrobMod (F.φT i) (algebraMap B (T i) d)}
    (f : X ⟶ Y) : locBaseChangeObj F i X ⟶ locBaseChangeObj F i Y :=
  (locBaseChange F i).map f

lemma etBaseChangeMap_id (i : ι) (X : WeakFrobMod F.φet (toLoc d d)) :
    etBaseChangeMap F i (𝟙 X) = 𝟙 _ := (etBaseChange F i).map_id X

lemma etBaseChangeMap_comp (i : ι) {X Y Z : WeakFrobMod F.φet (toLoc d d)} (f : X ⟶ Y)
    (g : Y ⟶ Z) : etBaseChangeMap F i (f ≫ g) = etBaseChangeMap F i f ≫ etBaseChangeMap F i g :=
  (etBaseChange F i).map_comp f g

lemma locBaseChangeMap_id (i : ι) (X : WeakFrobMod (F.φT i) (algebraMap B (T i) d)) :
    locBaseChangeMap F i (𝟙 X) = 𝟙 _ := (locBaseChange F i).map_id X

lemma locBaseChangeMap_comp (i : ι) {X Y Z : WeakFrobMod (F.φT i) (algebraMap B (T i) d)}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    locBaseChangeMap F i (f ≫ g) = locBaseChangeMap F i f ≫ locBaseChangeMap F i g :=
  (locBaseChange F i).map_comp f g

/-- A tuple of weak Frobenius modules whose gluing maps are isomorphisms of weak Frobenius
modules over `T i[1/d]`. No finiteness conditions. -/
structure WeakFrobTuple where
  /-- `M_et` with its Frobenius structure. -/
  et : WeakFrobMod F.φet (toLoc d d)
  /-- `M_i` with its Frobenius structure. -/
  loc : (i : ι) → WeakFrobMod (F.φT i) (algebraMap B (T i) d)
  /-- `α_i : M_et ⊗ T i[1/d] ≅ M_i ⊗ T i[1/d]`, an isomorphism of weak Frobenius modules over
  `T i[1/d]` (both sides with the base-changed Frobenius structures). -/
  glue : (i : ι) → etBaseChangeObj F i et ≅ locBaseChangeObj F i (loc i)

namespace WeakFrobTuple

variable {F}

/-- Morphisms: maps of the pieces compatible with the Frobenius structures (morphisms of weak
Frobenius modules) and with `α` (a commutative square of weak Frobenius modules over
`T i[1/d]`). -/
@[ext]
structure Hom (X Y : WeakFrobTuple F) where
  et : X.et ⟶ Y.et
  loc : (i : ι) → X.loc i ⟶ Y.loc i
  comm : ∀ i, etBaseChangeMap F i et ≫ (Y.glue i).hom =
    (X.glue i).hom ≫ locBaseChangeMap F i (loc i)

noncomputable instance : Category (WeakFrobTuple F) where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ => 𝟙 _, by
    intro i
    rw [etBaseChangeMap_id, locBaseChangeMap_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.et ≫ g.et, fun i => f.loc i ≫ g.loc i, by
    intro i
    rw [etBaseChangeMap_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc,
      ← locBaseChangeMap_comp]⟩

@[simp] lemma id_et (X : WeakFrobTuple F) : (𝟙 X : X ⟶ X).et = 𝟙 X.et := rfl
@[simp] lemma id_loc (X : WeakFrobTuple F) (i : ι) : (𝟙 X : X ⟶ X).loc i = 𝟙 (X.loc i) := rfl
@[simp] lemma comp_et {X Y Z : WeakFrobTuple F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).et = f.et ≫ g.et := rfl
@[simp] lemma comp_loc {X Y Z : WeakFrobTuple F} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ι) :
    (f ≫ g).loc i = f.loc i ≫ g.loc i := rfl

@[ext] lemma hom_ext {X Y : WeakFrobTuple F} {f g : X ⟶ Y} (h₁ : f.et = g.et)
    (h₂ : ∀ i, f.loc i = g.loc i) : f = g :=
  Hom.ext h₁ (funext h₂)

/-- Assemble functors into `M_et` and each `M_i`, with natural gluing isomorphisms, into a functor
to tuples. The functor laws are proved here once, for abstract component functors: proving them
directly for concrete base-change functors made Lean unfold `ModuleCat.extendScalars` (>12 GB). -/
noncomputable def lift {C : Type*} [Category C] (Get : C ⥤ WeakFrobMod F.φet (toLoc d d))
    (Gloc : (i : ι) → C ⥤ WeakFrobMod (F.φT i) (algebraMap B (T i) d))
    (glue : (X : C) → (i : ι) → etBaseChangeObj F i (Get.obj X) ≅
      locBaseChangeObj F i ((Gloc i).obj X))
    (nat : ∀ {X Y : C} (g : X ⟶ Y) (i : ι),
      etBaseChangeMap F i (Get.map g) ≫ (glue Y i).hom =
        (glue X i).hom ≫ locBaseChangeMap F i ((Gloc i).map g)) :
    C ⥤ WeakFrobTuple F where
  obj X := ⟨Get.obj X, fun i => (Gloc i).obj X, glue X⟩
  map g := ⟨Get.map g, fun i => (Gloc i).map g, nat g⟩
  map_id X := hom_ext (Get.map_id X) (fun i => (Gloc i).map_id X)
  map_comp f g := hom_ext (Get.map_comp f g) (fun i => (Gloc i).map_comp f g)

/-- The underlying linear tuple: the underlying modules and the underlying linear
isomorphisms `α_i`. -/
def toWeakTuple (X : WeakFrobTuple F) : WeakTuple d T where
  et := X.et.M
  loc i := (X.loc i).M
  glue i :=
    { hom := (X.glue i).hom.hom
      inv := (X.glue i).inv.hom
      hom_inv_id := congrArg WeakFrobMod.Hom.hom (X.glue i).hom_inv_id
      inv_hom_id := congrArg WeakFrobMod.Hom.hom (X.glue i).inv_hom_id }

end WeakFrobTuple

/-- Definition 3.22 (Frobenius version): a weak Frobenius tuple (whose `α_i` are already
isomorphisms of weak Frobenius modules) in which `M_et` and every `M_i` are finite projective
Frobenius modules. -/
def IsFrobTuple : ObjectProperty (WeakFrobTuple F) := fun X =>
  IsTuple d T X.toWeakTuple ∧ IsFrobenius F.φet (toLoc d d) X.et ∧
    ∀ i, IsFrobenius (F.φT i) (algebraMap B (T i) d) (X.loc i)

/-- The category `𝒢^φ_{(A,I),n}`. -/
abbrev FrobTuple := (IsFrobTuple F).FullSubcategory

/-- Definition 3.22, last sentence: for integers `a ≤ b`, an object of `𝒢^φ` has Frobenius height
in `[a, b]` if every `M_i` does (Definition 3.1(3)). The order `a ≤ b` is required even when there
are no indices `i`. -/
def FrobTuple.HasHeight {F : FrobData d T} (X : FrobTuple F) (a b : ℤ) : Prop :=
  a ≤ b ∧ ∀ i, PrimitivePurity.HasHeight (F.φT i) (algebraMap B (T i) d) (X.obj.loc i) a b

end PrimitivePurity
