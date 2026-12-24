import PrimitivePurity.Defs.Tuples

/-!
# The tensor product functor `Coh^φ → 𝒢^φ` on weak Frobenius modules

`baseChangeFrob : WeakFrobMod φ_B d ⥤ WeakFrobTuple F` sends `(M, φ_M)` to
`(M ⊗ B[1/d]; M ⊗ T i, canonical α)` with the base-changed Frobenius structures (source: the
tensor product functor of Theorem 3.23, `Ogus.tex` lines 1915–1924).

Since a weak Frobenius tuple carries each `α_i` as an isomorphism of weak Frobenius modules over
`T i[1/d]` (`Tuples.lean`), the definition needs the fact that the canonical linear isomorphism
`(M ⊗ B[1/d]) ⊗ T i[1/d] ≅ (M ⊗ T i) ⊗ T i[1/d]` (`baseChangeGlue`) commutes with the two
base-changed Frobenius structures: `baseChangeGlue_comm`, proved below by evaluation on unit
tensors. The private helpers are calculations with unit tensors `1 ⊗ x`.
-/

open CategoryTheory

noncomputable section

namespace PrimitivePurity

universe u

section IsoOfHom

variable {R : Type u} [CommRing R] {φ : R →+* R} {e : R}

/-- A linear isomorphism of the underlying modules whose forward map commutes with the Frobenius
structures is an isomorphism of weak Frobenius modules (the inverse then commutes as well). -/
noncomputable def WeakFrobMod.isoOfHom {X Y : WeakFrobMod φ e} (α : X.M ≅ Y.M)
    (comm : (frobPullbackInvert φ e).map α.hom ≫ Y.frob = X.frob ≫ (invert e).map α.hom) :
    X ≅ Y where
  hom := ⟨α.hom, comm⟩
  inv := ⟨α.inv, by
    change ((frobPullbackInvert φ e).mapIso α).inv ≫ X.frob = Y.frob ≫ ((invert e).mapIso α).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact comm.symm⟩
  hom_inv_id := WeakFrobMod.hom_ext α.hom_inv_id
  inv_hom_id := WeakFrobMod.hom_ext α.inv_hom_id

@[simp] lemma WeakFrobMod.isoOfHom_hom_hom {X Y : WeakFrobMod φ e} (α : X.M ≅ Y.M)
    (comm : (frobPullbackInvert φ e).map α.hom ≫ Y.frob = X.frob ≫ (invert e).map α.hom) :
    (WeakFrobMod.isoOfHom α comm).hom.hom = α.hom := rfl

@[simp] lemma WeakFrobMod.isoOfHom_inv_hom {X Y : WeakFrobMod φ e} (α : X.M ≅ Y.M)
    (comm : (frobPullbackInvert φ e).map α.hom ≫ Y.frob = X.frob ≫ (invert e).map α.hom) :
    (WeakFrobMod.isoOfHom α comm).inv.hom = α.inv := rfl

end IsoOfHom

/-! ### Unit tensors (private calculation helpers) -/

private abbrev extSc {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C) :=
  ModuleCat.extendScalars.{u} f
private abbrev unitMap {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C)
    (V : ModuleCat.{u} R) :=
  (ModuleCat.extendRestrictScalarsAdj f).unit.app V

/-- The unit tensor `1 ⊗ x` in the extended carrier, with its target scalar ring visible. -/
private def gen {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {V : ModuleCat.{u} R}
    (x : V) : (extSc f).obj V := unitMap f V x

private lemma gen_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {V W : ModuleCat.{u} R} (g : V ⟶ W) (x : V) :
    (extSc f).map g (gen f x) = gen f (g x) := rfl

private lemma gen_comp {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
    (f : R →+* S) (g : S →+* C) {V : ModuleCat.{u} R} (x : V) :
    (ModuleCat.extendScalarsComp f g).hom.app V (gen (g.comp f) x) = gen g (gen f x) :=
  ModuleCat.extendScalarsComp_hom_app_one_tmul f g V x

private lemma gen_comp_inv {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
    (f : R →+* S) (g : S →+* C) {V : ModuleCat.{u} R} (x : V) :
    (ModuleCat.extendScalarsComp f g).inv.app V (gen g (gen f x)) = gen (g.comp f) x := by
  rw [← gen_comp]
  exact ConcreteCategory.congr_hom ((ModuleCat.extendScalarsComp f g).hom_inv_id_app V) _

private lemma gen_cast {R S : Type u} [CommRing R] [CommRing S] {f g : R →+* S}
    (e : f = g) (p : extSc.{u} f = extSc g) {V : ModuleCat.{u} R} (x : V) :
    (eqToHom p).app V (gen f x) = gen g x := by
  subst g
  rfl

section ScalarChange

variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]

/-- Extension along either side of a commutative square has the same double unit. -/
private lemma square_gen (f : R →+* S) (g : S →+* A) (j : R →+* C) (k : C →+* A)
    (sq : g.comp f = k.comp j) {V : ModuleCat.{u} R} (x : V) :
    (((ModuleCat.extendScalarsComp f g).symm ≪≫ eqToIso (congrArg extSc.{u} sq) ≪≫
      ModuleCat.extendScalarsComp j k).hom.app V) (gen g (gen f x)) = gen k (gen j x) := by
  change (ModuleCat.extendScalarsComp j k).hom.app V
    ((eqToHom (congrArg extSc.{u} sq)).app V ((ModuleCat.extendScalarsComp f g).inv.app V _)) = _
  rw [gen_comp_inv, gen_cast sq, gen_comp]

private lemma double_ext (f : R →+* S) (g : S →+* C) {V : ModuleCat.{u} R} {W : ModuleCat.{u} C}
    {a b : (extSc g).obj ((extSc f).obj V) ⟶ W}
    (hab : ∀ x : V, a (gen g (gen f x)) = b (gen g (gen f x))) : a = b := by
  apply ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).injective
  exact ModuleCat.ExtendScalars.hom_ext hab

private lemma gen_induction (f : R →+* S) {V : ModuleCat.{u} R} (P : (extSc f).obj V → Prop)
    (hgen : ∀ x : V, P (gen f x)) (hsmul : ∀ (s : S) z, P z → P (s • z))
    (hadd : ∀ z w, P z → P w → P (z + w)) (z : (extSc f).obj V) : P z := by
  induction z using TensorProduct.inductionOn with
  | tmul s v =>
    have hs := ModuleCat.ExtendScalars.smul_tmul f s (1 : S) v
    rw [@mul_one S _ s] at hs
    exact hs ▸ hsmul s (gen f v) (hgen v)
  | add z w hz hw => exact hadd z w hz hw

private lemma gen_add (f : R →+* S) {V : ModuleCat.{u} R} (x y : V) :
    gen f (x+y) = gen f x + gen f y := (unitMap f V).hom.map_add x y

private lemma gen_smul (f : R →+* S) {V : ModuleCat.{u} R} (r : R) (x : V) :
    gen f (r • x) = f r • gen f x := (unitMap f V).hom.map_smul r x

variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}

/-- The map on already-localized elements induced by a base change. -/
private def locGen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (z : (invert r).obj V) : (invert s).obj ((extSc f).obj V) :=
  (baseChangeInvertIso f he).hom.app V (gen (locHom f he) z)

private lemma locGen_gen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R} (v : V) :
    locGen f he (gen (toLoc r) v) = gen (toLoc s) (gen f v) :=
  square_gen _ _ _ _ (locHom_comp_toLoc f he) v

private lemma locGen_add (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (z w : (invert r).obj V) : locGen f he (z+w) = locGen f he z + locGen f he w := by
  unfold locGen
  rw [gen_add]
  exact ((baseChangeInvertIso f he).hom.app V).hom.map_add _ _

private lemma locGen_smul (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (a : Localization.Away r) (z : (invert r).obj V) :
    locGen f he (a • z) = locHom f he a • locGen f he z := by
  unfold locGen
  rw [gen_smul]
  exact ((baseChangeInvertIso f he).hom.app V).hom.map_smul _ _

private lemma changed_frob_apply (f : R →+* S) (hf : f.comp φ = ψ.comp f) (he : f r = s)
    (N : WeakFrobMod φ r) (z : (frobPullbackInvert ψ s).obj ((extSc f).obj N.M)) :
    (((WeakFrobMod.baseChange f hf he).obj N).frob z : (invert s).obj ((extSc f).obj N.M)) =
      (baseChangeInvertIso f he).hom.app N.M
        ((extSc (locHom f he)).map N.frob ((baseChangeFrobIso f hf he).hom.app N.M z)) := rfl

private lemma changed_frob_gen (f : R →+* S) (hf : f.comp φ = ψ.comp f) (he : f r = s)
    (N : WeakFrobMod φ r) (x : N.M) :
    (((WeakFrobMod.baseChange f hf he).obj N).frob
        (gen (frobToLoc ψ s) (V := (extSc f).obj N.M) (gen f (V := N.M) x)) :
          (invert s).obj ((extSc f).obj N.M)) =
      locGen f he (V := N.M) (N.frob (gen (frobToLoc φ r) (V := N.M) x)) := by
  let u := gen (frobToLoc ψ s) (V := (extSc f).obj N.M) (gen f (V := N.M) x)
  let v := gen (frobToLoc φ r) (V := N.M) x
  let k := locHom f he
  have e : (baseChangeFrobIso f hf he).hom.app N.M u =
      gen k (V := (frobPullbackInvert φ r).obj N.M) v :=
    square_gen f (frobToLoc ψ s) (frobToLoc φ r) k (locHom_comp_frobToLoc f hf he).symm x
  refine (changed_frob_apply f hf he N u).trans ?_
  exact congrArg (fun z => (baseChangeInvertIso f he).hom.app N.M z)
    ((congrArg (fun z => (extSc k).map N.frob z) e).trans (gen_map k N.frob v))

private lemma twice_changed_frob_gen {t : C} {χ : C →+* C}
    (f : R →+* S) (hf : f.comp φ = ψ.comp f) (hr : f r = s)
    (g : S →+* C) (hg : g.comp ψ = χ.comp g) (hs : g s = t)
    (N : WeakFrobMod φ r) (x : N.M) :
    ((WeakFrobMod.baseChange g hg hs).obj ((WeakFrobMod.baseChange f hf hr).obj N)).frob
        (gen (frobToLoc χ t) (V := (extSc g).obj ((extSc f).obj N.M))
          (gen g (V := (extSc f).obj N.M) (gen f (V := N.M) x))) =
      locGen g hs (V := (extSc f).obj N.M)
        (locGen f hr (V := N.M) (N.frob (gen (frobToLoc φ r) x))) :=
  (changed_frob_gen g hg hs ((WeakFrobMod.baseChange f hf hr).obj N) (gen f (V := N.M) x)).trans
    (congrArg (locGen g hs (V := (extSc f).obj N.M)) (changed_frob_gen f hf hr N x))

end ScalarChange

variable {B : Type u} [CommRing B] {d : B}
variable {ι : Type u} {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)]

private lemma baseGlue_gen (i : ι) {V : ModuleCat.{u} B} (x : V) :
    (baseChangeGlue d T i).hom.app V (gen (etMap d T i) (gen (toLoc d) x)) =
      gen (locMap d T i) (gen (algebraMap B (T i)) x) :=
  square_gen _ _ _ _ (etMap_comp_algebraMap d T i) x

/-- The two ways around a chart square agree after a further localization. -/
private lemma locHom_square (i : ι) :
    (locHom (etMap d T i) (etMap_d d T i)).comp (locHom (toLoc d) rfl) =
      (locHom (locMap d T i) rfl).comp (locHom (algebraMap B (T i)) rfl) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  conv_lhs =>
    rw [RingHom.comp_assoc, locHom_comp_toLoc, ← RingHom.comp_assoc, locHom_comp_toLoc,
      RingHom.comp_assoc]
  conv_rhs =>
    rw [RingHom.comp_assoc, locHom_comp_toLoc, ← RingHom.comp_assoc, locHom_comp_toLoc,
      RingHom.comp_assoc]
  rw [etMap_comp_algebraMap]

private lemma glue_localized (i : ι) {V : ModuleCat.{u} B} (z : (invert d).obj V) :
    (invert (locMap d T i (algebraMap B (T i) d))).map ((baseChangeGlue d T i).hom.app V)
        (locGen (etMap d T i) (etMap_d d T i) (locGen (toLoc d) rfl z)) =
      locGen (locMap d T i) rfl (locGen (algebraMap B (T i)) rfl z) := by
  induction z using gen_induction (toLoc d) with
  | hgen x => rw [locGen_gen, locGen_gen, locGen_gen, locGen_gen, gen_map, baseGlue_gen]
  | hsmul a z hz =>
    simp only [locGen_smul]
    let G := (invert (locMap d T i (algebraMap B (T i) d))).map ((baseChangeGlue d T i).hom.app V)
    refine (G.hom.map_smul _ _).trans ?_
    rw [show G _ = _ from hz]
    exact congrArg (fun t => t • _) (RingHom.congr_fun (locHom_square (d := d) (T := T) i) a)
  | hadd z w hz hw =>
    simp only [locGen_add]
    let G := (invert (locMap d T i (algebraMap B (T i) d))).map ((baseChangeGlue d T i).hom.app V)
    exact (G.hom.map_add _ _).trans (congrArg₂ (· + ·) hz hw)

/-! ### The canonical gluing is Frobenius-compatible -/

variable (F : FrobData d T)

/-- The canonical isomorphism `(M ⊗ B[1/d]) ⊗ T i[1/d] ≅ (M ⊗ T i) ⊗ T i[1/d]` commutes with the
base-changed Frobenius structures of both sides. -/
theorem baseChangeGlue_comm (N : WeakFrobMod F.φB d) (i : ι) :
    (frobPullbackInvert (F.φTet i) (locMap d T i (algebraMap B (T i) d))).map
        ((baseChangeGlue d T i).hom.app N.M) ≫
      (locBaseChangeObj F i
        ((WeakFrobMod.baseChange (algebraMap B (T i)) (F.algebraMap_comp i) rfl).obj N)).frob =
    (etBaseChangeObj F i ((WeakFrobMod.baseChange (toLoc d) F.toLoc_comp rfl).obj N)).frob ≫
      (invert (locMap d T i (algebraMap B (T i) d))).map ((baseChangeGlue d T i).hom.app N.M) := by
  let G := (baseChangeGlue d T i).hom.app N.M
  let a := algebraMap B (T i)
  let j := etMap d T i
  let k := locMap d T i
  let t := k (a d)
  apply ((ModuleCat.extendRestrictScalarsAdj (frobToLoc (F.φTet i) t)).homEquiv _ _).injective
  apply double_ext (toLoc d) j
  intro x
  let L := (WeakFrobMod.baseChange a (F.algebraMap_comp i) rfl).obj N
  let Q := (locBaseChange F i).obj L
  let Φ := frobToLoc (F.φTet i) t
  have hG := congrArg (fun w : Q.M => Q.frob (gen Φ w)) (baseGlue_gen (d := d) (T := T) i x)
  set_option maxRecDepth 4096 in
    refine hG.trans
      ((twice_changed_frob_gen a (F.algebraMap_comp i) rfl k (F.locMap_comp i) rfl N x).trans ?_)
  refine (glue_localized i _).symm.trans ?_
  have het := twice_changed_frob_gen (toLoc d) F.toLoc_comp rfl j (F.etMap_comp i)
    (etMap_d d T i) N x
  set_option maxRecDepth 4096 in
    exact congrArg (fun z => (invert t).map G z) het.symm

/-- The tensor product functor on weak Frobenius modules over `B`:
`(M, φ_M) ↦ (M ⊗ B[1/d]; M ⊗ T i, canonical α)`, with the base-changed Frobenius structures;
each `α_i` is the canonical isomorphism `baseChangeGlue`, as an isomorphism of weak Frobenius
modules by `baseChangeGlue_comm`. -/
noncomputable def baseChangeFrob : WeakFrobMod F.φB d ⥤ WeakFrobTuple F :=
  WeakFrobTuple.lift (WeakFrobMod.baseChange (toLoc d) F.toLoc_comp rfl)
    (fun i => WeakFrobMod.baseChange (algebraMap B (T i)) (F.algebraMap_comp i) rfl)
    (fun M i => WeakFrobMod.isoOfHom ((baseChangeGlue d T i).app M.M) (baseChangeGlue_comm F M i))
    (fun g i => WeakFrobMod.hom_ext ((baseChangeGlue d T i).hom.naturality g.hom))

end PrimitivePurity
