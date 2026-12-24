import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Algebra.Regular.SMul
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Flat.EquationalCriterion
import PrimitivePurity.Proofs.FiniteLevel
import PrimitivePurity.Infinite.Defs.Saturated
import PrimitivePurity.Infinite.Defs.Tuples
import PrimitivePurity.Proofs.Completion
import Mathlib.RingTheory.Flat.TorsionFree
import PrimitivePurity.Proofs.UniformDifference
import Mathlib.RingTheory.Finiteness.Projective
import PrimitivePurity.Proofs.UniformDifference.Module
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! # Proof of Theorem 3.29

This file proves Theorem 3.29 of arXiv:2606.22637v1 (`Ogus.tex` lines 2135–2148), under the
hypothesis that the Frobenius of the prism is finite. The statement, in
`PrimitivePurity/Infinite/Statements/Thm329.lean`, is proved by `exact Proof.primitivePurity_infinite P hφ`
from this file. Readers checking the statement do not need to read this file: Lean checks it. It was
assembled mechanically from separately checked lemma files during development, which is why it is long. -/

section
open CategoryTheory
universe u
namespace PrimitivePurity.Proof.Infinite

/-! Detection of injectivity and surjectivity modulo p, used at
Ogus.tex 2219–2227 and 2234–2236. -/
noncomputable abbrev modMap {R : Type u} [CommRing R] (p : ℕ) {V W : ModuleCat.{u} R} (f : V ⟶ W) :=
  f.hom.reduceModIdeal (Ideal.span {(p : R)})

/-- Divide a kernel element successively by p and use separation. -/
lemma injective_of_inputs {R : Type u} [CommRing R] (p : ℕ) {V W : ModuleCat.{u} R} (f : V ⟶ W)
    (hs : IsHausdorff (Ideal.span {(p : R)}) V) (hw : IsSMulRegular W (p : R))
    (hi : Function.Injective (modMap p f)) : Function.Injective f.hom := by
  let I := Ideal.span {(p : R)}
  have divide (x : V) (hx : f x = 0) : ∃ y : V, (p : R) • y = x ∧ f y = 0 := by
    have hz : (I • (⊤ : Submodule R V)).mkQ x = 0 := hi (by
      rw [map_zero]
      change (I • (⊤ : Submodule R W)).mkQ (f x) = 0
      rw [hx, map_zero])
    have hm := (Submodule.Quotient.mk_eq_zero (I • (⊤ : Submodule R V))).mp hz
    change x ∈ Ideal.span {(p : R)} • (⊤ : Submodule R V) at hm
    rw [Submodule.ideal_span_singleton_smul] at hm
    obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hm
    refine ⟨y, hy, hw ?_⟩
    exact (f.hom.map_smul (p : R) y).symm.trans ((congrArg f hy).trans (hx.trans (smul_zero (p : R)).symm))
  have powers (n : ℕ) (x : V) (hx : f x = 0) : ∃ y : V, (p : R) ^ n • y = x := by
    induction n generalizing x with
    | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨y, hy, hfy⟩ := divide x hx
      obtain ⟨z, hz⟩ := ih y hfy
      exact ⟨z, by rw [pow_succ', mul_smul, hz, hy]⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply hs.haus x
  intro n
  apply SModEq.zero.mpr
  obtain ⟨y, hy⟩ := powers n x hx
  rw [← hy]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) Submodule.mem_top

/-- Lift preimages by successive approximation. The target must be separated. -/
lemma surjective_of_inputs {R : Type u} [CommRing R] (p : ℕ) {V W : ModuleCat.{u} R} (f : V ⟶ W)
    (hc : IsAdicComplete (Ideal.span {(p : R)}) V) (hs : IsHausdorff (Ideal.span {(p : R)}) W)
    (hu : Function.Surjective (modMap p f)) : Function.Surjective f.hom := by
  let _ := hc
  let _ := hs
  apply surjective_of_mkQ_comp_surjective (I := Ideal.span {(p : R)})
  intro y
  obtain ⟨x, hx⟩ := hu y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨v, hx⟩

/-- A finite module over a complete noetherian ring is complete. Use the map
from the tensor product with the complete coefficient ring (Stacks 00MA). -/
lemma complete_finite_of_inputs {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hc : IsAdicComplete I R) (V : ModuleCat.{u} R) (hf : Module.Finite R V) :
    IsAdicComplete I V := by
  let _ := hc
  let _ := hf
  refine AdicCompletion.of_bijective_iff.mp
    ⟨AdicCompletion.of_injective_iff.mpr (IsHausdorff.of_le_jacobson I V (IsAdicComplete.le_jacobson I)), ?_⟩
  intro z
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I V z
  induction t using TensorProduct.inductionOn with
  | tmul r v =>
    obtain ⟨a, rfl⟩ := (AdicCompletion.of_bijective I R).surjective r
    refine ⟨a • v, ?_⟩
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
    exact (algebraMap_smul (AdicCompletion I R) a (AdicCompletion.of I V v)).symm
  | add s t hs ht =>
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy⟩ := ht
    exact ⟨x+y, by rw [map_add, hx, hy, map_add]⟩

end PrimitivePurity.Proof.Infinite
end

section
open CategoryTheory
noncomputable section
universe u
namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-! The integral equalizer and its projections, Ogus.tex 2159–2164. -/
abbrev Et (X : InfFrobTupleCat P) := (res (algebraMap A P.AEt)).obj X.obj.et.M

abbrev Loc (X : InfFrobTupleCat P) (q : P.Ass) := (res (algebraMap A (P.ALoc q))).obj (X.obj.loc q).M

abbrev Overlap (X : InfFrobTupleCat P) (q : P.Ass) :=
  (res (algebraMap A (P.ALoc q))).obj ((res (P.locToLocEt q)).obj ((P.locOverlap q).obj (X.obj.loc q)).M)

def left (X : InfFrobTupleCat P) (q : P.Ass) : Et X ⟶ Overlap X q :=
  (res (algebraMap A P.AEt)).map (unitMap (P.etToLocEt q) _ ≫
    (res (P.etToLocEt q)).map (X.obj.glue q).hom.hom) ≫
  (ModuleCat.restrictScalarsComp'App _ (P.etToLocEt q) _ rfl _).inv ≫
  (ModuleCat.restrictScalarsComp'App _ (P.locToLocEt q) _ (P.etToLocEt_comp_algebraMap q) _).hom

def right (X : InfFrobTupleCat P) (q : P.Ass) : Loc X q ⟶ Overlap X q :=
  (res (algebraMap A (P.ALoc q))).map (unitMap (P.locToLocEt q) _)

def equalizer (X : InfFrobTupleCat P) : Submodule A (Et X × ∀ q, Loc X q) where
  carrier := {z | ∀ q, left X q z.1 = right X q (z.2 q)}
  zero_mem' q := (left X q).hom.map_zero.trans (right X q).hom.map_zero.symm
  add_mem' := by
    intro x y hx hy q
    exact ((left X q).hom.map_add ..).trans ((congrArg₂ (· + ·) (hx q) (hy q)).trans
      ((right X q).hom.map_add ..).symm)
  smul_mem' := by
    intro a x hx q
    exact ((left X q).hom.map_smul a _).trans ((congrArg (a • ·) (hx q)).trans
      ((right X q).hom.map_smul a _).symm)

abbrev carrier (X : InfFrobTupleCat P) := ModuleCat.of A (equalizer X)

def etValue (X : InfFrobTupleCat P) : carrier X ⟶ Et X :=
  ModuleCat.ofHom (X := carrier X) (Y := Et X) ((LinearMap.fst A _ _).comp (equalizer X).subtype)

def locValue (X : InfFrobTupleCat P) (q : P.Ass) : carrier X ⟶ Loc X q :=
  ModuleCat.ofHom (X := carrier X) (Y := Loc X q)
    (((LinearMap.proj q).comp (LinearMap.snd A _ _)).comp (equalizer X).subtype)

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.IntersectionLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-! The integral equalizer, Ogus.tex 2159–2164 and 2169–2176. -/
private lemma map_congr_ideal {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {I : Ideal R} {x y : M} (f : M →ₗ[R] N)
    (h : x ≡ y [SMOD I • (⊤ : Submodule R M)]) :
    f x ≡ f y [SMOD I • (⊤ : Submodule R N)] :=
  congrArg (f.reduceModIdeal I) h

/-- A Cauchy sequence for the smaller ideal has a limit for the larger one.
Each congruence for the smaller ideal survives because its quotient is separated. -/
private lemma complete_smaller {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I J : Ideal R} (hle : I ≤ J) (hc : IsAdicComplete J R) : IsAdicComplete I R := by
  let _ := hc
  have mono (n : ℕ) : I ^ n • (⊤ : Submodule R R) ≤ J ^ n • ⊤ :=
    Submodule.smul_mono (Ideal.pow_right_mono hle n) le_rfl
  refine { toIsHausdorff := IsHausdorff.of_le_jacobson _ _ (hle.trans (IsAdicComplete.le_jacobson J))
           prec' := ?_ }
  intro f hf
  obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec (f := f) (fun {m n} h => (hf h).mono (mono m))
  refine ⟨L, fun n => ?_⟩
  let Q := I ^ n • (⊤ : Submodule R R)
  change Q.mkQ (f n) = Q.mkQ L
  let _ : IsHausdorff J (R ⧸ Q) := IsHausdorff.of_le_jacobson _ _ (IsAdicComplete.le_jacobson J)
  apply (IsHausdorff.eq_iff_smodEq (I := J)).mpr
  intro k
  have h : Q.mkQ (f n) = Q.mkQ (f (max n k)) := hf (le_max_left n k)
  rw [h]
  exact map_congr_ideal Q.mkQ ((hL (max n k)).mono
    (Submodule.pow_smul_top_le J R (le_max_right n k)))

private lemma complete_local_ring (q : P.Ass) :
    IsAdicComplete (Ideal.span {(p : P.ALoc q)}) (P.ALoc q) := by
  let S := Localization.AtPrime (q : Ideal A)
  let J := (P.locIdeal q).map (algebraMap S (P.ALoc q))
  let _ := P.isNoetherianRing_ALoc q
  apply complete_smaller (J := J) _ (AdicCompletion.isAdicComplete_self _
    (Submodule.fg_span (Set.Finite.insert _ (Set.finite_singleton _))))
  rw [Ideal.span_singleton_le_iff_mem, ← map_natCast (algebraMap S (P.ALoc q)) p]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))

private lemma locToLocEt_inj (q : P.Ass) : Function.Injective (P.locToLocEt q) := by
  let _ := complete_local_ring q
  intro x y h
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : P.ALoc q)})).mpr
  intro n
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  have hr := congrArg (P.reduceLocEt n q) h
  rw [P.reduceLocEt_locToLocEt, P.reduceLocEt_locToLocEt] at hr
  obtain ⟨j, hj⟩ := IsLocalization.Away.exists_of_eq (P.modPMap n q (P.dModP n)) hr
  exact IsLeftRegular.pow j (P.isSMulRegular_d_ALocModP n q) hj

private lemma unit_injective {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (V : ModuleCat.{u} R) [Module.Flat R V] :
    Function.Injective (unitMap f V).hom := by
  let _ := f.toAlgebra
  let _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective ..).mpr hf
  exact Module.Flat.tensorProduct_mk_injective R V S

end PrimitivePurity.Proof.Infinite.IntersectionLemmas

namespace PrimitivePurity.Proof.Infinite
open IntersectionLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma right_injective (X : InfFrobTupleCat P) (q : P.Ass) : Function.Injective (right X q) := by
  let _ : Module.Projective (P.ALoc q) (X.obj.loc q).M := (X.property.2 q).2.1
  exact unit_injective (P.locToLocEt q) (locToLocEt_inj q) (X.obj.loc q).M

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma etValue_injective (X : InfFrobTupleCat P) : Function.Injective (etValue X) := by
  intro x y h
  apply Subtype.ext
  refine Prod.ext h (funext fun q => right_injective X q ?_)
  exact (x.property q).symm.trans ((congrArg (left X q) h).trans (y.property q))

lemma etValue_range (X : InfFrobTupleCat P) :
    Set.range (etValue X).hom = infIntersectionSet X.obj := by
  ext e
  constructor
  · rintro ⟨x, rfl⟩ q
    exact ⟨x.val.2 q, x.property q⟩
  · intro h
    classical
    exact ⟨⟨(e, fun q => (h q).choose), fun q => (h q).choose_spec⟩, rfl⟩

def etEval (X : InfFrobTupleCat P) : (extSc (algebraMap A P.AEt)).obj (carrier X) ⟶ X.obj.et.M :=
  ((ModuleCat.extendRestrictScalarsAdj _).homEquiv _ _).symm (etValue X)

def locEval (X : InfFrobTupleCat P) (q : P.Ass) :
    (extSc (algebraMap A (P.ALoc q))).obj (carrier X) ⟶ (X.obj.loc q).M :=
  ((ModuleCat.extendRestrictScalarsAdj _).homEquiv _ _).symm (locValue X q)

lemma map_pair {X Y : InfFrobTupleCat P} (f : X ⟶ Y) (x : carrier X) (q : P.Ass) :
    left Y q (f.hom.et.hom (etValue X x)) = right Y q ((f.hom.loc q).hom (locValue X q x)) := by
  have h := ConcreteCategory.congr_hom (congrArg WeakFrobMod.Hom.hom (f.hom.comm q))
    (unitMap (P.etToLocEt q) _ (etValue X x))
  exact h.trans (congrArg (((P.locOverlap q).map (f.hom.loc q)).hom) (x.property q))

def map {X Y : InfFrobTupleCat P} (f : X ⟶ Y) : carrier X ⟶ carrier Y :=
  ModuleCat.ofHom (X := carrier X) (Y := carrier Y)
    { toFun := fun x => ⟨(f.hom.et.hom (etValue X x), fun q => (f.hom.loc q).hom (locValue X q x)),
        map_pair f x⟩
      map_add' := fun _ _ => etValue_injective Y (f.hom.et.hom.hom.map_add _ _)
      map_smul' := fun a _ => etValue_injective Y
        (((res (algebraMap A P.AEt)).map f.hom.et.hom).hom.map_smul a _) }

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.IntersectionLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

private lemma complete_res {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (V : ModuleCat.{u} S) (p : ℕ)
    (hc : IsAdicComplete (Ideal.span {(p : S)}) V) :
    IsAdicComplete (Ideal.span {(p : R)}) ((res f).obj V) := by
  let _ := f.toAlgebra
  let _ := Module.compHom V f
  let _ : IsScalarTower R S V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  apply (IsAdicComplete.map_algebraMap_iff (S := S) (Ideal.span {(p : R)}) V).mp
  simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using hc

private lemma complete_et_module (X : InfFrobTupleCat P) :
    IsAdicComplete (Ideal.span {(p : A)}) (Et X) := by
  let _ := P.isNoetherianRing_away
  let _ : IsNoetherianRing P.AEt := isNoetherianRing_completion _
  exact complete_res _ _ _ (complete_finite_of_inputs _ P.isAdicComplete_AEt _ X.property.1.1)

private lemma complete_loc_module (X : InfFrobTupleCat P) (q : P.Ass) :
    IsAdicComplete (Ideal.span {(p : A)}) (Loc X q) := by
  let _ := P.isNoetherianRing_ALoc q
  exact complete_res _ _ _ (complete_finite_of_inputs _ (complete_local_ring q) _ (X.property.2 q).1)

open scoped TensorProduct in
private lemma finite_extend {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (V : ModuleCat.{u} R) [Module.Finite R V] :
    Module.Finite S ((extSc f).obj V) := by
  let _ := f.toAlgebra
  exact inferInstanceAs (Module.Finite S (S ⊗[R] V))

open scoped TensorProduct in
private lemma flat_extend {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (V : ModuleCat.{u} R) [Module.Flat R V] :
    Module.Flat S ((extSc f).obj V) := by
  let _ := f.toAlgebra
  exact inferInstanceAs (Module.Flat S (S ⊗[R] V))

private lemma overlap_separated (X : InfFrobTupleCat P) (q : P.Ass) :
    IsHausdorff (Ideal.span {(p : A)}) (Overlap X q) := by
  let V := ((P.locOverlap q).obj (X.obj.loc q)).M
  let _ : Module.Finite (P.ALoc q) (X.obj.loc q).M := (X.property.2 q).1
  let _ : Module.Finite (P.ALocEt q) V :=
    finite_extend (P.locToLocEt q) (X.obj.loc q).M
  let _ := P.isNoetherianRing_ALocAway q
  let _ : IsNoetherianRing (P.ALocEt q) := isNoetherianRing_completion _
  have hc := complete_finite_of_inputs _ (P.isAdicComplete_ALocEt q) V inferInstance
  exact (complete_res _ _ _ (complete_res (P.locToLocEt q) _ _ hc)).toIsHausdorff

private lemma overlap_regular (X : InfFrobTupleCat P) (q : P.Ass) :
    IsSMulRegular (Overlap X q) (p : A) := by
  let V := ((P.locOverlap q).obj (X.obj.loc q)).M
  let _ : Module.Projective (P.ALoc q) (X.obj.loc q).M := (X.property.2 q).2.1
  let _ : Module.Flat (P.ALocEt q) V :=
    flat_extend (P.locToLocEt q) (X.obj.loc q).M
  have hr : IsLeftRegular (p : P.ALocEt q) := P.isSMulRegular_p_ALocEt q
  have hv : IsSMulRegular V (p : P.ALocEt q) :=
    Module.Flat.isSMulRegular_of_isRegular ⟨hr, fun {x y} h => hr (by simpa only [mul_comm] using h)⟩
  change IsSMulRegular V (P.locToLocEt q (algebraMap A (P.ALoc q) (p : A)))
  simpa only [map_natCast] using hv

private lemma congr_pow_iff {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (a : R) (n : ℕ) (x y : M) :
    x ≡ y [SMOD (Ideal.span {a}) ^ n • (⊤ : Submodule R M)] ↔
      ∃ z : M, a ^ n • z = x - y := by
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

end PrimitivePurity.Proof.Infinite.IntersectionLemmas

namespace PrimitivePurity.Proof.Infinite
open IntersectionLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma complete (X : InfFrobTupleCat P) : IsAdicComplete (Ideal.span {(p : A)}) (carrier X) := by
  let I := Ideal.span {(p : A)}
  let hE := complete_et_module X
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have zero_proj {V : ModuleCat.{u} A} (g : carrier X ⟶ V) (hs : IsHausdorff I V) :
        g x = 0 := hs.haus _ fun n => by
      simpa only [map_zero] using map_congr_ideal g.hom (hx n)
    exact Subtype.ext (Prod.ext (zero_proj (etValue X) hE.toIsHausdorff)
      (funext fun q => zero_proj (locValue X q) (complete_loc_module X q).toIsHausdorff))
  · intro f hf
    obtain ⟨e, he⟩ := hE.toIsPrecomplete.prec (f := fun n => etValue X (f n))
      (fun {m n} h => map_congr_ideal (etValue X).hom (hf h))
    have localLimit (q : P.Ass) := (complete_loc_module X q).toIsPrecomplete.prec
      (f := fun n => locValue X q (f n))
      (fun {m n} h => map_congr_ideal (locValue X q).hom (hf h))
    choose l hl using localLimit
    have glue (q : P.Ass) : left X q e = right X q (l q) := by
      let _ := overlap_separated X q
      apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
      intro n
      have he' := map_congr_ideal (left X q).hom (he n)
      have hl' := map_congr_ideal (right X q).hom (hl q n)
      exact he'.symm.trans (((f n).property q) ▸ hl')
    let L : carrier X := ⟨(e, l), glue⟩
    refine ⟨L, fun n => (congr_pow_iff _ _ _ _).mpr ?_⟩
    obtain ⟨a, ha⟩ := (congr_pow_iff _ _ _ _).mp (he n)
    choose b hb using fun q => (congr_pow_iff _ _ _ _).mp (hl q n)
    have hpair (q : P.Ass) : left X q a = right X q (b q) := by
      apply IsSMulRegular.pow n (overlap_regular X q)
      change (p : A) ^ n • (left X q).hom a = (p : A) ^ n • (right X q).hom (b q)
      rw [← (left X q).hom.map_smul, ← (right X q).hom.map_smul, ha, hb q, map_sub, map_sub]
      exact congrArg₂ (· - ·) ((f n).property q) (glue q)
    exact ⟨⟨(a, b), hpair⟩, Subtype.ext (Prod.ext ha (funext hb))⟩

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma regular_of_inputs (X : InfFrobTupleCat P) (r : A) (hr : IsSMulRegular A r) :
    IsSMulRegular (carrier X) r := by
  let := P.flat_AEt
  let _ : Module.Projective P.AEt X.obj.et.M := X.property.1.2.1
  have hreg : IsLeftRegular (algebraMap A P.AEt r) := hr.of_flat (S := P.AEt)
  have hinj : IsSMulRegular X.obj.et.M (algebraMap A P.AEt r) :=
    Module.Flat.isSMulRegular_of_isRegular ⟨hreg, fun {x y} h => hreg (by simpa only [mul_comm] using h)⟩
  intro x y h
  apply etValue_injective X
  apply hinj
  exact ((etValue X).hom.map_smul r x).symm.trans
    ((congrArg (etValue X) h).trans ((etValue X).hom.map_smul r y))

lemma regular_p (X : InfFrobTupleCat P) : IsSMulRegular (carrier X) (p : A) :=
  regular_of_inputs X _ P.p_regular

lemma regular_d (X : InfFrobTupleCat P) : IsSMulRegular (carrier X) P.d :=
  regular_of_inputs X _ P.d_regular

/-! Finite intersections and the inverse limit, Ogus.tex 2167–2183.
In the tower, index n denotes reduction modulo p^(n+1). -/
def reducedEt (X : InfFrobTupleCat P) (k : ℕ) :=
  (WeakFrobMod.baseChange (P.reduceEt k) (P.reduceEt_comp_φEt k)
    (P.reduceEt_algebraMap k P.d)).obj X.obj.et

def reducedLoc (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :=
  (WeakFrobMod.baseChange (Ideal.Quotient.mk (Ideal.span {(p : P.ALoc q) ^ k}))
    (ψ := P.φALocModP k q) (φ := P.φALoc q) (RingHom.ext fun _ => rfl)
    (d := algebraMap A (P.ALoc q) P.d)
    (e := algebraMap (P.ModP k) (P.ALocModP k q) (P.dModP k)) rfl).obj (X.obj.loc q)

def scalarSquare {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    (f : R →+* S) (g : S →+* U) (j : R →+* T) (k : T →+* U) (sq : g.comp f = k.comp j) :
    extSc f ⋙ extSc g ≅ extSc j ⋙ extSc k :=
  (ModuleCat.extendScalarsComp _ _).symm ≪≫ eqToIso (congrArg extSc.{u} sq) ≪≫
    ModuleCat.extendScalarsComp _ _

def reducedGlue (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    (etBaseChangeObj (P.frobData k) q (reducedEt X k)).M ≅
      (locBaseChangeObj (P.frobData k) q (reducedLoc X k q)).M :=
  let α := X.obj.glue q
  let underlyingIso : ((P.etOverlap q).obj X.obj.et).M ≅ ((P.locOverlap q).obj (X.obj.loc q)).M :=
    ⟨α.hom.hom, α.inv.hom, congrArg WeakFrobMod.Hom.hom α.hom_inv_id,
      congrArg WeakFrobMod.Hom.hom α.inv_hom_id⟩
  ((scalarSquare _ _ _ _ (P.reduceLocEt_comp_etToLocEt k q)).app _).symm ≪≫
    (extSc (P.reduceLocEt k q)).mapIso underlyingIso ≪≫
    (scalarSquare _ _ _ _ (RingHom.ext (P.reduceLocEt_locToLocEt k q))).app _

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.TowerLemmas.TowerAux

/-! Unit tensor formulas for the reduction squares at Ogus.tex 2168. -/
/-- The unit tensor `1 ⊗ x` in the extended carrier, with its target scalar ring visible. -/
def gen {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {V : ModuleCat.{u} R}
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
lemma square_gen (f : R →+* S) (g : S →+* A) (j : R →+* C) (k : C →+* A)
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

lemma gen_induction (f : R →+* S) {V : ModuleCat.{u} R} (P : (extSc f).obj V → Prop)
    (hgen : ∀ x : V, P (gen f x)) (hsmul : ∀ (s : S) z, P z → P (s • z))
    (hadd : ∀ z w, P z → P w → P (z + w)) (z : (extSc f).obj V) : P z := by
  induction z using TensorProduct.inductionOn with
  | tmul s v =>
    have hs := ModuleCat.ExtendScalars.smul_tmul f s (1 : S) v
    rw [@mul_one S _ s] at hs
    exact hs ▸ hsmul s (gen f v) (hgen v)
  | add z w hz hw => exact hadd z w hz hw

lemma gen_add (f : R →+* S) {V : ModuleCat.{u} R} (x y : V) :
    gen f (x+y) = gen f x + gen f y := (unitMap f V).hom.map_add x y

lemma gen_smul (f : R →+* S) {V : ModuleCat.{u} R} (r : R) (x : V) :
    gen f (r • x) = f r • gen f x := (unitMap f V).hom.map_smul r x

end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}

/-- The map on already-localized elements induced by a base change. -/
def locGen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (z : (invert r).obj V) : (invert s).obj ((extSc f).obj V) :=
  (baseChangeInvertIso f he).hom.app V (gen (locHom f he) z)

lemma locGen_gen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R} (v : V) :
    locGen f he (gen (toLoc r) v) = gen (toLoc s) (gen f v) :=
  square_gen _ _ _ _ (locHom_comp_toLoc f he) v

lemma locGen_add (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (z w : (invert r).obj V) : locGen f he (z+w) = locGen f he z + locGen f he w := by
  unfold locGen
  rw [gen_add]
  exact ((baseChangeInvertIso f he).hom.app V).hom.map_add _ _

lemma locGen_smul (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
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

lemma changed_frob_gen (f : R →+* S) (hf : f.comp φ = ψ.comp f) (he : f r = s)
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

section Square
variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable (f : R →+* S) (g : S →+* U) (j : R →+* T) (k : T →+* U) (sq : g.comp f = k.comp j)
variable {r : R} {s : S} {t : T} {w : U}
variable (hf : f r = s) (hg : g s = w) (hj : j r = t) (hk : k t = w)

include sq in
private lemma square_locHom :
    (locHom g hg).comp (locHom f hf) = (locHom k hk).comp (locHom j hj) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  simp only [RingHom.comp_assoc, locHom_comp_toLoc]
  rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, locHom_comp_toLoc, locHom_comp_toLoc,
    RingHom.comp_assoc, RingHom.comp_assoc, sq]

private lemma square_locGen {V : ModuleCat.{u} R} (z : (invert r).obj V) :
    (invert w).map ((scalarSquare f g j k sq).hom.app V)
        (locGen g hg (locGen f hf z)) = locGen k hk (locGen j hj z) := by
  induction z using gen_induction (toLoc r) with
  | hgen x =>
    rw [locGen_gen, locGen_gen, locGen_gen, locGen_gen, gen_map]
    exact congrArg (gen (toLoc w)) (square_gen f g j k sq x)
  | hsmul a z hz =>
    simp only [locGen_smul]
    let G := (invert w).map ((scalarSquare f g j k sq).hom.app V)
    refine (G.hom.map_smul _ _).trans ?_
    rw [show G _ = _ from hz]
    exact congrArg (fun c => c • _) (RingHom.congr_fun (square_locHom f g j k sq hf hg hj hk) a)
  | hadd z w hz hw =>
    simp only [locGen_add]
    exact (((invert _).map _).hom.map_add _ _).trans (congrArg₂ (· + ·) hz hw)

set_option maxRecDepth 4096 in
private def squareFrobIso {φ : R →+* R} {ψ : S →+* S} {χ : T →+* T} {θ : U →+* U}
    (h₁ : f.comp φ = ψ.comp f) (h₂ : g.comp ψ = θ.comp g)
    (h₃ : j.comp φ = χ.comp j) (h₄ : k.comp χ = θ.comp k) (N : WeakFrobMod φ r) :
    (WeakFrobMod.baseChange g h₂ hg).obj ((WeakFrobMod.baseChange f h₁ hf).obj N) ≅
      (WeakFrobMod.baseChange k h₄ hk).obj ((WeakFrobMod.baseChange j h₃ hj).obj N) := by
  apply WeakFrobMod.isoOfHom ((scalarSquare f g j k sq).app N.M)
  apply ((ModuleCat.extendRestrictScalarsAdj (frobToLoc θ w)).homEquiv _ _).injective
  apply double_ext f g
  intro x
  let Q := (WeakFrobMod.baseChange k h₄ hk).obj ((WeakFrobMod.baseChange j h₃ hj).obj N)
  let G := (scalarSquare f g j k sq).hom.app N.M
  have e := congrArg (fun z : Q.M => Q.frob (gen (frobToLoc θ w) z)) (square_gen f g j k sq x)
  refine e.trans ((twice_changed_frob_gen j h₃ hj k h₄ hk N x).trans ?_)
  refine (square_locGen f g j k sq hf hg hj hk _).symm.trans ?_
  exact congrArg (fun z => (invert w).map G z) (twice_changed_frob_gen f h₁ hf g h₂ hg N x).symm

abbrev compatible {B : Type u} [CommRing B] {φ : B →+* B} {d : B}
    (V W : WeakFrobMod φ d) (t : V.M ⟶ W.M) :=
  (frobPullbackInvert φ d).map t ≫ W.frob = V.frob ≫ (invert d).map t

theorem compatible_comp {B : Type u} [CommRing B] {φ : B →+* B} {d : B}
    {V W Z : WeakFrobMod φ d} {t : V.M ⟶ W.M} {v : W.M ⟶ Z.M}
    (h : compatible V W t) (h' : compatible W Z v) : compatible V Z (t ≫ v) := by
  unfold compatible at *
  rw [Functor.map_comp, Category.assoc, h', ← Category.assoc, h, Category.assoc, ← Functor.map_comp]

theorem compatible_square {φ : R →+* R} {ψ : S →+* S} {χ : T →+* T} {θ : U →+* U}
    (h₁ : f.comp φ = ψ.comp f) (h₂ : g.comp ψ = θ.comp g)
    (h₃ : j.comp φ = χ.comp j) (h₄ : k.comp χ = θ.comp k) (N : WeakFrobMod φ r) :
    let V := (WeakFrobMod.baseChange g h₂ hg).obj ((WeakFrobMod.baseChange f h₁ hf).obj N)
    let W := (WeakFrobMod.baseChange k h₄ hk).obj ((WeakFrobMod.baseChange j h₃ hj).obj N)
    compatible V W ((scalarSquare f g j k sq).hom.app N.M) ∧
      compatible W V ((scalarSquare f g j k sq).inv.app N.M) :=
  let e := squareFrobIso f g j k sq hf hg hj hk h₁ h₂ h₃ h₄ N
  ⟨e.hom.comm, e.inv.comm⟩

end Square
end PrimitivePurity.Proof.Infinite.TowerLemmas.TowerAux
end

noncomputable section
set_option maxRecDepth 4096
universe u
namespace PrimitivePurity.Proof.Infinite.TowerLemmas.TowerCharts
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

/-! Reduction of the glued tuple and its tower, Ogus.tex 2167–2183. -/
abbrev powIdeal (p k : ℕ) (R : Type u) [CommRing R] := Ideal.span {(p : R) ^ k}

abbrev overlapV (X : InfFrobTupleCat P) (q : P.Ass) := ((P.locOverlap q).obj (X.obj.loc q)).M

private abbrev locRed (k : ℕ) (q : P.Ass) := Ideal.Quotient.mk (powIdeal p k (P.ALoc q))

private abbrev etChart (k : ℕ) (q : P.Ass) := etMap (P.dModP k) (P.ALocModP k) q

private abbrev locChart (k : ℕ) (q : P.Ass) := locMap (P.dModP k) (P.ALocModP k) q

private def originalGlue (X : InfFrobTupleCat P) (q : P.Ass) :
    ((P.etOverlap q).obj X.obj.et).M ≅ overlapV X q :=
  ⟨(X.obj.glue q).hom.hom, (X.obj.glue q).inv.hom, congrArg WeakFrobMod.Hom.hom (X.obj.glue q).hom_inv_id,
    congrArg WeakFrobMod.Hom.hom (X.obj.glue q).inv_hom_id⟩

private def redOverlap (P : OrientedTransversalRegularPrism p A) (k : ℕ) (q : P.Ass) :
    WeakFrobMod (P.φLocEt q) (P.dLocEt q) ⥤
      WeakFrobMod ((P.frobData k).φTet q)
        (locMap (P.dModP k) (P.ALocModP k) q (algebraMap (P.ModP k) (P.ALocModP k q) (P.dModP k))) :=
  WeakFrobMod.baseChange (φ := P.φLocEt q) (ψ := (P.frobData k).φTet q) (d := P.dLocEt q)
    (e := locMap (P.dModP k) (P.ALocModP k) q (algebraMap (P.ModP k) (P.ALocModP k q) (P.dModP k)))
    (P.reduceLocEt k q) (P.reduceLocEt_comp_φLocEt k q)
    (P.reduceLocEt_locToLocEt k q (algebraMap A (P.ALoc q) P.d))

private def towerEtBefore (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :=
  (redOverlap P k q).obj ((P.etOverlap q).obj X.obj.et)

private def towerLocBefore (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :=
  (redOverlap P k q).obj ((P.locOverlap q).obj (X.obj.loc q))

private def towerEtAfter (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :=
  etBaseChangeObj (P.frobData k) q (reducedEt X k)

private def towerLocAfter (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :=
  locBaseChangeObj (P.frobData k) q (reducedLoc X k q)

private def etSquare (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    (towerEtBefore X k q).M ≅ (towerEtAfter X k q).M :=
  (scalarSquare (P.etToLocEt q) (P.reduceLocEt k q) (P.reduceEt k) (etChart k q)
    (P.reduceLocEt_comp_etToLocEt k q)).app X.obj.et.M

private def locSquare (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    (towerLocBefore X k q).M ≅ (towerLocAfter X k q).M :=
  (scalarSquare (P.locToLocEt q) (P.reduceLocEt k q) (locRed k q) (locChart k q)
    (RingHom.ext (P.reduceLocEt_locToLocEt k q))).app (X.obj.loc q).M

private def chartGlue (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    (towerEtBefore X k q).M ≅ (towerLocBefore X k q).M :=
  (extSc (P.reduceLocEt k q)).mapIso (originalGlue X q)

private def towerInvComm {B : Type u} [CommRing B] {φ : B →+* B} {d : B}
    (V W : WeakFrobMod φ d) (i : W.M ≅ V.M) : Prop := compatible V W i.inv

private lemma towerReverseSquare
    {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    (f : R →+* S) (g : S →+* U) (j : R →+* T) (k : T →+* U) (sq : g.comp f = k.comp j)
    {r : R} {s : S} {t : T} {w : U}
    (hf : f r = s) (hg : g s = w) (hj : j r = t) (hk : k t = w)
    {φ : R →+* R} {ψ : S →+* S} {χ : T →+* T} {θ : U →+* U}
    (h₁ : f.comp φ = ψ.comp f) (h₂ : g.comp ψ = θ.comp g)
    (h₃ : j.comp φ = χ.comp j) (h₄ : k.comp χ = θ.comp k) (N : WeakFrobMod φ r) :
    towerInvComm ((WeakFrobMod.baseChange k h₄ hk).obj ((WeakFrobMod.baseChange j h₃ hj).obj N))
      ((WeakFrobMod.baseChange g h₂ hg).obj ((WeakFrobMod.baseChange f h₁ hf).obj N))
      ((scalarSquare f g j k sq).app N.M) :=
  (compatible_square f g j k sq hf hg hj hk h₁ h₂ h₃ h₄ N).2

private lemma tower_etCompat (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    towerInvComm (towerEtAfter X k q) (towerEtBefore X k q) (etSquare X k q) :=
  towerReverseSquare (P.etToLocEt q) (P.reduceLocEt k q) (P.reduceEt k)
    (etMap (P.dModP k) (P.ALocModP k) q) (P.reduceLocEt_comp_etToLocEt k q)
    (P.etToLocEt_d q) (P.reduceLocEt_locToLocEt k q (algebraMap A (P.ALoc q) P.d))
    (P.reduceEt_algebraMap k P.d) (etMap_d _ _ q)
    (P.etToLocEt_comp_φEt q) (P.reduceLocEt_comp_φLocEt k q)
    (P.reduceEt_comp_φEt k) ((P.frobData k).etMap_comp q) X.obj.et

private lemma tower_locCompat (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    compatible (towerLocBefore X k q) (towerLocAfter X k q) (locSquare X k q).hom :=
  (compatible_square (P.locToLocEt q) (P.reduceLocEt k q)
    (Ideal.Quotient.mk (Ideal.span {(p : P.ALoc q)^k})) (locMap (P.dModP k) (P.ALocModP k) q)
    (RingHom.ext (P.reduceLocEt_locToLocEt k q))
    (P.locToLocEt_d q) (P.reduceLocEt_locToLocEt k q (algebraMap A (P.ALoc q) P.d)) rfl rfl
    (P.locToLocEt_comp_φALoc q) (P.reduceLocEt_comp_φLocEt k q)
    (χ := P.φALocModP k q) (RingHom.ext fun _ => rfl) ((P.frobData k).locMap_comp q) (X.obj.loc q)).1

private lemma tower_glueCompat (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    compatible (towerEtBefore X k q) (towerLocBefore X k q) (chartGlue X k q).hom :=
  ((redOverlap P k q).map (X.obj.glue q).hom).comm

private def towerComposite (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    (towerEtAfter X k q).M ≅ (towerLocAfter X k q).M :=
  (etSquare X k q).symm ≪≫ chartGlue X k q ≪≫ locSquare X k q

private lemma tower_compMaps {B : Type u} [CommRing B] {φ : B →+* B} {d : B}
    {V W Z T : WeakFrobMod φ d} {i : W.M ≅ V.M} {g : W.M ≅ Z.M} {j : Z.M ≅ T.M}
    (hi : towerInvComm V W i) (hg : compatible W Z g.hom) (hj : compatible Z T j.hom) :
    compatible V T (i.symm ≪≫ g ≪≫ j).hom :=
  compatible_comp hi (compatible_comp hg hj)

private lemma tower_compCompat (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    compatible (towerEtAfter X k q) (towerLocAfter X k q) (towerComposite X k q).hom :=
  tower_compMaps (i := etSquare X k q) (g := chartGlue X k q) (j := locSquare X k q)
    (tower_etCompat X k q) (tower_glueCompat X k q) (tower_locCompat X k q)

private lemma tower_reducedEq (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    reducedGlue X k q = towerComposite X k q := rfl

lemma tower_frobCompatible (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    compatible (towerEtAfter X k q) (towerLocAfter X k q) (reducedGlue X k q).hom :=
  (tower_reducedEq X k q).symm ▸ tower_compCompat X k q

end PrimitivePurity.Proof.Infinite.TowerLemmas.TowerCharts

namespace PrimitivePurity.Proof.Infinite
open TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

lemma reducedGlue_comm (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    (frobPullbackInvert _ _).map (reducedGlue X k q).hom ≫
        (locBaseChangeObj (P.frobData k) q (reducedLoc X k q)).frob =
      (etBaseChangeObj (P.frobData k) q (reducedEt X k)).frob ≫
        (invert _).map (reducedGlue X k q).hom := by
  exact TowerCharts.tower_frobCompatible X k q

end PrimitivePurity.Proof.Infinite
end

noncomputable section
universe u
namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

def rawLevel (X : InfFrobTupleCat P) (k : ℕ) : WeakFrobTuple (P.frobData k) :=
  ⟨reducedEt X k, reducedLoc X k, fun q => WeakFrobMod.isoOfHom (reducedGlue X k q)
    (reducedGlue_comm X k q)⟩

end PrimitivePurity.Proof.Infinite
end

noncomputable section
set_option maxRecDepth 4096
universe u
namespace PrimitivePurity.Proof.Infinite.TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

open scoped TensorProduct in
private lemma proj_change {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (V : ModuleCat.{u} R) (h : Module.Finite R V ∧ Module.Projective R V) :
    Module.Finite S ((extSc f).obj V) ∧ Module.Projective S ((extSc f).obj V) := by
  let _ := f.toAlgebra
  let _ := h.1
  let _ := h.2
  exact ⟨inferInstanceAs (Module.Finite S (S ⊗[R] V)),
    inferInstanceAs (Module.Projective S (S ⊗[R] V))⟩

private lemma iso_change {R S : Type u} [CommRing R] [CommRing S]
    {φ : R →+* R} {ψ : S →+* S} {r : R} {s : S} (f : R →+* S)
    (hf : f.comp φ = ψ.comp f) (he : f r = s) (N : WeakFrobMod φ r) (hi : IsIso N.frob) :
    IsIso (((WeakFrobMod.baseChange f hf he).obj N).frob) := by
  change IsIso ((baseChangeFrobIso f hf he).hom.app N.M ≫
    (extSc (locHom f he)).map N.frob ≫ (baseChangeInvertIso f he).hom.app N.M)
  infer_instance

end PrimitivePurity.Proof.Infinite.TowerLemmas

namespace PrimitivePurity.Proof.Infinite
open TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

lemma rawLevel_property (X : InfFrobTupleCat P) (k : ℕ) : IsFrobTuple (P.frobData k) (rawLevel X k) := by
  have hE := proj_change (P.reduceEt k) X.obj.et.M ⟨X.property.1.1, X.property.1.2.1⟩
  have hL (q : P.Ass) := proj_change (Ideal.Quotient.mk (Ideal.span {(p : P.ALoc q) ^ k}))
    (X.obj.loc q).M ⟨(X.property.2 q).1, (X.property.2 q).2.1⟩
  exact ⟨⟨hE, hL⟩, ⟨hE.1, iso_change _ _ _ _ X.property.1.2.2.2⟩,
    fun q => ⟨(hL q).1, iso_change _ _ _ _ (X.property.2 q).2.2.2⟩⟩

end PrimitivePurity.Proof.Infinite
end

noncomputable section
universe u
namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

def tupleLevel (X : InfFrobTupleCat P) (k : ℕ) : FrobTuple (P.frobData k) :=
  ⟨rawLevel X k, rawLevel_property X k⟩

abbrev level (X : InfFrobTupleCat P) (n : ℕ) :=
  frobObject (P.frobData (n+1)) (Bridge.core P (n+1)) (tupleLevel X (n+1))

end PrimitivePurity.Proof.Infinite
end

noncomputable section
set_option maxRecDepth 4096
universe u
namespace PrimitivePurity.Proof.Infinite.TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

private lemma flat_regular {R : Type u} [CommRing R] (V : ModuleCat.{u} R) [Module.Flat R V]
    (r : R) (hr : IsLeftRegular r) : IsSMulRegular V r :=
  Module.Flat.isSMulRegular_of_isRegular ⟨hr, fun {x y} h => hr (by simpa only [mul_comm] using h)⟩

section HeightBounds
variable {R : Type u} [CommRing R] {φ : R →+* R} {d : R}

open scoped ChangeOfRings TensorProduct in
/-- Clearing denominators in `N[1/r] = R[1/r] ⊗_R N`: every element times some `r ^ k` is
`1 ⊗ n`. -/
private lemma tower_clear {R : Type u} [CommRing R] (r : R) (N : ModuleCat.{u} R)
    (z : (invert r).obj N) :
    ∃ k : ℕ, ∃ n : N, (toLoc r (r ^ k)) • z = toInvert r N n := by
  have hadd : ∀ z w : (invert r).obj N,
      (∃ k : ℕ, ∃ n : N, (toLoc r (r ^ k)) • z = toInvert r N n) →
      (∃ k : ℕ, ∃ n : N, (toLoc r (r ^ k)) • w = toInvert r N n) →
      ∃ k : ℕ, ∃ n : N, (toLoc r (r ^ k)) • (z + w) = toInvert r N n := by
    rintro z w ⟨k₁, n₁, h₁⟩ ⟨k₂, n₂, h₂⟩
    refine ⟨k₁ + k₂, r ^ k₂ • n₁ + r ^ k₁ • n₂, ?_⟩
    have e₁ : toLoc r (r ^ (k₁ + k₂)) • z = toLoc r (r ^ k₂) • (toLoc r (r ^ k₁) • z) := by
      rw [smul_smul, ← map_mul, ← pow_add, add_comm]
    have e₂ : toLoc r (r ^ (k₁ + k₂)) • w = toLoc r (r ^ k₁) • (toLoc r (r ^ k₂) • w) := by
      rw [smul_smul, ← map_mul, ← pow_add]
    rw [smul_add, e₁, e₂, h₁, h₂, map_add, map_smul, map_smul]
    rfl
  induction z using TensorProduct.inductionOn with
  | tmul s n =>
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hb⟩ :=
      IsLocalization.surj (Submonoid.powers r) (show Localization.Away r from s)
    refine ⟨k, b • n, ?_⟩
    rw [map_smul]
    show (toLoc r (r ^ k) * (show Localization.Away r from s)) ⊗ₜ[R, toLoc r] n =
      (toLoc r b * 1) ⊗ₜ[R, toLoc r] n
    rw [mul_one, mul_comm]
    exact congrArg (fun t : Localization.Away r => t ⊗ₜ[R, toLoc r] n) hb
  | add z w hz hw => exact hadd z w hz hw

private abbrev tower_scalarPull (X : WeakFrobMod φ d) := (ModuleCat.extendScalars φ).obj X.M

/-- The integral Frobenius pullback maps to the localized lattice. -/
private def action (X : WeakFrobMod φ d) :
    tower_scalarPull X ⟶ (ModuleCat.restrictScalars (toLoc d)).obj ((invert d).obj X.M) :=
  toInvert d (tower_scalarPull X) ≫ (ModuleCat.restrictScalars (toLoc d)).map
    ((ModuleCat.extendScalarsComp φ (toLoc d)).inv.app X.M ≫ X.frob)

private lemma action_unit (X : WeakFrobMod φ d) (x : X.M) :
    action X (gen φ x) = X.frob (gen (frobToLoc φ d) x) := by
  let e := (ModuleCat.extendScalarsComp φ (toLoc d)).app X.M
  have h := ModuleCat.extendScalarsComp_hom_app_one_tmul φ (toLoc d) X.M x
  exact congrArg X.frob ((congrArg e.inv h.symm).trans
    (ConcreteCategory.congr_hom e.hom_inv_id _))

private lemma span_units {S : Type u} [CommRing S] (g : R →+* S) (M : ModuleCat.{u} R) :
    Submodule.span S (Set.range (gen g (V := M))) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    change S at s
    have h := ModuleCat.ExtendScalars.smul_tmul g s (1 : S) x
    rw [mul_one] at h
    exact h ▸ Submodule.smul_mem _ (s : S) (Submodule.subset_span ⟨x, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

private lemma action_range (X : WeakFrobMod φ d) :
    LinearMap.range (action X).hom = frobImage φ d X := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← span_units φ X.M]
    apply Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr _)
    rintro _ ⟨x, rfl⟩
    change action X (gen φ x) ∈ frobImage φ d X
    rw [action_unit]
    exact Submodule.subset_span ⟨x, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨gen φ x, action_unit X x⟩

private lemma uniform_clear (d : R) (M N : ModuleCat.{u} R) [Module.Finite R M]
    (F : (invert d).obj M ⟶ (invert d).obj N) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ x : M, ∃ y : N,
      toLoc d (d^j) • F (gen (toLoc d) x) = gen (toLoc d) y := by
  classical
  let Z := (res (toLoc d)).obj ((invert d).obj N)
  let U : Submodule R Z := LinearMap.range (toInvert d N).hom
  let G : M ⟶ Z := toInvert d M ≫ (res (toLoc d)).map F
  have point (x : M) : ∃ k : ℕ, d^k • G x ∈ U := by
    obtain ⟨k, y, hy⟩ := tower_clear d N (G x)
    exact ⟨k, y, hy.symm⟩
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨t.sup (fun x => (point x).choose), fun j hj x => ?_⟩
  suffices h : d^j • G x ∈ U by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy.symm⟩
  have hx : x ∈ Submodule.span R (t : Set M) := ht.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Difference.raiseExponent ((Finset.le_sup hy).trans hj) (point y).choose_spec
  | zero => rw [map_zero, smul_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact U.add_mem hx hy
  | smul a x _ hx => rw [map_smul, smul_comm]; exact U.smul_mem a hx

private lemma nat_coeff (r : R) (j : ℕ) :
    ((dUnit r ^ (j : ℤ) : (Localization.Away r)ˣ) : Localization.Away r) = toLoc r (r ^ j) := by
  rw [map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

private lemma inv_coeff_smul (r : R) (j : ℕ) (W : ModuleCat.{u} (Localization.Away r)) (z : W) :
    ((dUnit r ^ (-(j : ℤ)) : (Localization.Away r)ˣ) : Localization.Away r) • (toLoc r (r ^ j) • z) = z := by
  rw [← nat_coeff, zpow_neg, smul_smul, Units.inv_mul, one_smul]

private lemma local_height_bound (N : WeakFrobMod φ d) (hN : IsFrobenius φ d N)
    (hp : Module.Projective R N.M) (hd : IsLeftRegular d) :
    ∃ k : ℕ, ∀ j ≥ k, HasHeight φ d N (-(j : ℤ)) j := by
  let _ := hN.1
  let _ := hN.2
  let F := (ModuleCat.extendScalarsComp φ (toLoc d)).symm.app N.M ≪≫ asIso N.frob
  let _ : Module.Finite R (tower_scalarPull N) := (proj_change φ N.M ⟨hN.1, hp⟩).1
  obtain ⟨k, hf⟩ := uniform_clear d (tower_scalarPull N) N.M F.hom
  obtain ⟨l, hi⟩ := uniform_clear d N.M (tower_scalarPull N) F.inv
  refine ⟨max k l, fun j hj => ⟨by omega, hN, flat_regular _ d hd, ?_, ?_⟩⟩
  · intro x
    obtain ⟨y, hy⟩ := hi j ((le_max_right ..).trans hj) x
    rw [← action_range]
    refine ⟨y, ?_⟩
    have cancel : F.hom (F.inv (gen (toLoc d) x)) = gen (toLoc d) x :=
      ConcreteCategory.congr_hom F.inv_hom_id _
    have h := (congrArg F.hom hy.symm).trans ((F.hom.hom.map_smul _ _).trans
      (congrArg (fun z : (invert d).obj N.M => toLoc d (d ^ j) • z) cancel))
    exact h.trans (congrArg (fun c : Localization.Away d => c • gen (toLoc d) (V := N.M) x)
      (nat_coeff d j).symm)
  · intro z hz
    rw [← action_range] at hz
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨y, hy⟩ := hf j ((le_max_left ..).trans hj) x
    refine ⟨y, ?_⟩
    exact (inv_coeff_smul d j ((invert d).obj N.M) (F.hom (gen (toLoc d) x))).symm.trans
      (congrArg (fun z : (invert d).obj N.M =>
        ((dUnit d ^ (-(j : ℤ)) : (Localization.Away d)ˣ) : Localization.Away d) • z) hy)

end HeightBounds
end PrimitivePurity.Proof.Infinite.TowerLemmas

namespace PrimitivePurity.Proof.Infinite
open TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

lemma exists_height (X : InfFrobTupleCat P) : ∃ a b : ℤ, a ≤ b ∧ X.HasHeight a b := by
  classical
  let _ := P.regular
  have bounds (q : P.Ass) : ∃ k : ℕ, ∀ j ≥ k, HasHeight _ _ (X.obj.loc q) (-(j : ℤ)) j := by
    let _ := Module.Flat.trans A (Localization.AtPrime (q : Ideal A)) (P.ALoc q)
    exact local_height_bound (X.obj.loc q) (X.property.2 q).2.2 (X.property.2 q).2.1
      (P.d_regular.of_flat (S := P.ALoc q))
  choose k hk using bounds
  let _ : Finite P.Ass := (Bridge.core P 1).finiteIndex
  obtain ⟨b, hb⟩ := (Set.finite_range k).bddAbove
  exact ⟨-(b : ℤ), b, by omega, by omega, fun q => hk q b (hb (Set.mem_range_self q))⟩

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.TowerLemmas.TowerAux
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-! Reduction of the glued tuple and its tower, Ogus.tex 2167–2183. -/
lemma gen_surj {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (V : ModuleCat.{u} R) (hf : Function.Surjective f) :
    Function.Surjective (gen f (V := V)) := by
  intro z
  induction z using gen_induction f with
  | hgen x => exact ⟨x, rfl⟩
  | hsmul s z hz =>
    obtain ⟨r, rfl⟩ := hf s
    obtain ⟨x, rfl⟩ := hz
    exact ⟨r • x, gen_smul f r x⟩
  | hadd z w hz hw =>
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨y, rfl⟩ := hw
    exact ⟨x+y, gen_add f x y⟩

end PrimitivePurity.Proof.Infinite.TowerLemmas.TowerAux

namespace PrimitivePurity.Proof.Infinite.TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux
section HeightChange
variable {R S : Type u} [CommRing R] [CommRing S]
variable {φ : R →+* R} {ψ : S →+* S} {r : R} {s : S}
variable (f : R →+* S) (hc : f.comp φ = ψ.comp f) (he : f r = s) (N : WeakFrobMod φ r)

private abbrev coeff (d : R) (i : ℤ) : Localization.Away d :=
  ((dUnit d ^ i : (Localization.Away d)ˣ) : Localization.Away d)

private lemma locHom_coeff (i : ℤ) : locHom f he (coeff r i) = coeff s i := by
  have h : Units.map (locHom f he).toMonoidHom (dUnit r) = dUnit s := by
    apply Units.ext
    exact (RingHom.congr_fun (locHom_comp_toLoc f he) r).trans (congrArg (toLoc s) he)
  change ((Units.map (locHom f he).toMonoidHom ((dUnit r) ^ i) : (Localization.Away s)ˣ) :
    Localization.Away s) = _
  rw [map_zpow, h]

private lemma locGen_zero : locGen f he (V := N.M) 0 = 0 :=
  (congrArg ((baseChangeInvertIso f he).hom.app N.M) ((unitMap (locHom f he) ((invert r).obj N.M)).hom.map_zero)).trans
    (((baseChangeInvertIso f he).hom.app N.M).hom.map_zero)

private lemma image_forward (z : (invert r).obj N.M) (hz : z ∈ frobImage φ r N) :
    locGen f he z ∈ frobImage ψ s ((WeakFrobMod.baseChange f hc he).obj N) := by
  let U := frobImage ψ s ((WeakFrobMod.baseChange f hc he).obj N)
  let belongs (w : (invert s).obj ((extSc f).obj N.M)) : Prop := w ∈ U
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    exact (congrArg belongs (changed_frob_gen f hc he N x)).mp (Submodule.subset_span ⟨gen f x, rfl⟩)
  | zero => exact (congrArg belongs (locGen_zero f he N)).mpr U.zero_mem
  | add x y _ _ hx hy =>
    exact (congrArg belongs (locGen_add f he (V := N.M) x y)).mpr (U.add_mem hx hy)
  | smul a x _ hx =>
    have eq := (locGen_smul f he (V := N.M) (toLoc r a) x).trans
      (congrArg (fun c => c • locGen f he (V := N.M) x) (RingHom.congr_fun (locHom_comp_toLoc f he) a))
    exact (congrArg belongs eq).mpr (U.smul_mem (f a) hx)

private lemma image_lift (hs : Function.Surjective f) (z : (invert s).obj ((extSc f).obj N.M))
    (hz : z ∈ frobImage ψ s ((WeakFrobMod.baseChange f hc he).obj N)) :
    ∃ y ∈ frobImage φ r N, locGen f he y = z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, rfl⟩ := hz
    obtain ⟨x, rfl⟩ := gen_surj f N.M hs w
    exact ⟨_, Submodule.subset_span ⟨x, rfl⟩, (changed_frob_gen f hc he N x).symm⟩
  | zero =>
    exact ⟨0, zero_mem _, locGen_zero f he N⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x'+y', add_mem hx' hy', locGen_add f he x' y'⟩
  | smul a x _ hx =>
    obtain ⟨b, rfl⟩ := hs a
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨toLoc r b • y, Submodule.smul_mem _ b hy, ?_⟩
    exact (locGen_smul f he (V := N.M) (toLoc r b) y).trans
      (congrArg (fun c => c • locGen f he (V := N.M) y) (RingHom.congr_fun (locHom_comp_toLoc f he) b))

private lemma height_change (hs : Function.Surjective f) (a b : ℤ) (h : HasHeight φ r N a b)
    (hF : IsFrobenius ψ s ((WeakFrobMod.baseChange f hc he).obj N))
    (hreg : IsSMulRegular ((extSc f).obj N.M) s) :
    HasHeight ψ s ((WeakFrobMod.baseChange f hc he).obj N) a b := by
  refine ⟨h.1, hF, hreg, ?_, ?_⟩
  · intro m
    obtain ⟨x, rfl⟩ := gen_surj f N.M hs m
    have hb := image_forward f hc he N _ (h.2.2.2.1 x)
    change locGen f he (coeff r b • gen (toLoc r) x) ∈ _ at hb
    rwa [locGen_smul, locHom_coeff, locGen_gen] at hb
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := image_lift f hc he N hs z hz
    obtain ⟨m, hm⟩ := h.2.2.2.2 y hy
    change y = coeff r a • gen (toLoc r) m at hm
    exact ⟨gen f m, by rw [hm, locGen_smul, locHom_coeff, locGen_gen]; rfl⟩

end HeightChange
end PrimitivePurity.Proof.Infinite.TowerLemmas

namespace PrimitivePurity.Proof.Infinite
open TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

lemma tupleLevel_height (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b)
    (h : X.HasHeight a b) (k : ℕ) : (tupleLevel X k).HasHeight a b := by
  refine ⟨hab, fun q => ?_⟩
  let _ : Module.Projective (P.ALocModP k q) (reducedLoc X k q).M := ((rawLevel_property X k).1.2 q).2
  exact height_change _ _ _ (X.obj.loc q) Ideal.Quotient.mk_surjective a b (h.2 q)
    ((rawLevel_property X k).2.2 q) (flat_regular (reducedLoc X k q).M _ (P.isSMulRegular_d_ALocModP k q))

end PrimitivePurity.Proof.Infinite
end

noncomputable section
universe u
namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma level_height (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (n : ℕ) :
    HasHeight _ _ (level X n) a b :=
  height _ (Bridge.core P _) (Bridge.frobFacts P _) _ a b hab (tupleLevel_height X a b hab h _)

abbrev π (P : OrientedTransversalRegularPrism p A) (n : ℕ) : A →+* P.ModP (n+1) := Ideal.Quotient.mk _

abbrev levelRes (X : InfFrobTupleCat P) (n : ℕ) := (res (π P n)).obj (level X n).M

abbrev residueEtModule (X : InfFrobTupleCat P) (n : ℕ) := (extSc (P.reduceEt (n+1))).obj X.obj.et.M

def coord (X : InfFrobTupleCat P) (n : ℕ) (z : levelRes X n) : residueEtModule X n := z.val

def residueEt (X : InfFrobTupleCat P) (n : ℕ) (e : X.obj.et.M) : residueEtModule X n :=
  unitMap (P.reduceEt (n+1)) X.obj.et.M e

end PrimitivePurity.Proof.Infinite
end

noncomputable section
set_option maxRecDepth 4096
universe u
namespace PrimitivePurity.Proof.Infinite.TowerLemmas.TowerAux
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma gen_congr {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal R) (e : (R ⧸ I) ≃+* S) (he : ∀ r, e (Ideal.Quotient.mk I r) = f r)
    (V : ModuleCat.{u} R) (x y : V) :
    gen f x = gen f y ↔ x ≡ y [SMOD I • (⊤ : Submodule R V)] := by
  let N := I • (⊤ : Submodule R V)
  let _ : Module S (V ⧸ N) := Module.compHom _ e.symm.toRingHom
  let W := ModuleCat.of S (V ⧸ N)
  let q : V ⟶ (res f).obj W := ModuleCat.ofHom (X := V) (Y := (res f).obj W)
    { toFun := N.mkQ
      map_add' := N.mkQ.map_add
      map_smul' := fun r v => by
        change N.mkQ (r • v) = (e.symm (f r)) • N.mkQ v
        rw [← he, e.symm_apply_apply]
        exact N.mkQ.map_smul r v }
  constructor
  · intro h
    let E := (ModuleCat.extendRestrictScalarsAdj f).homEquiv V W
    have eval (v : V) : E.symm q (gen f v) = q v := ConcreteCategory.congr_hom (E.apply_symm_apply q) v
    exact (eval x).symm.trans ((congrArg (E.symm q) h).trans (eval y))
  · intro h
    apply sub_eq_zero.mp
    change (unitMap f V) x - (unitMap f V) y = 0
    rw [← map_sub]
    have kill : I • (⊤ : Submodule R V) ≤ LinearMap.ker (unitMap f V).hom := by
      apply Submodule.smul_le.mpr
      intro r hr v _
      change gen f (r • v) = 0
      rw [show gen f (r • v) = f r • gen f v from (unitMap f V).hom.map_smul r v,
        ← he, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero, zero_smul]
    exact kill (SModEq.sub_mem.mp h)

abbrev powIdeal (p k : ℕ) (R : Type u) [CommRing R] := Ideal.span {(p : R) ^ k}

lemma et_congr (X : InfFrobTupleCat P) (n : ℕ) (x y : X.obj.et.M) :
    residueEt X n x = residueEt X n y ↔
      x ≡ y [SMOD powIdeal p (n+1) P.AEt • (⊤ : Submodule P.AEt X.obj.et.M)] :=
  gen_congr _ _ (P.quotAEtEquiv _) (P.quotAEtEquiv_mk _) _ x y

abbrev overlapV (X : InfFrobTupleCat P) (q : P.Ass) := ((P.locOverlap q).obj (X.obj.loc q)).M

private lemma square_inv_gen {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    (f : R →+* S) (g : S →+* U) (j : R →+* T) (k : T →+* U) (sq : g.comp f = k.comp j)
    {V : ModuleCat.{u} R} (x : V) :
    ((scalarSquare f g j k sq).inv.app V) (gen k (gen j x)) = gen g (gen f x) := by
  rw [← square_gen f g j k sq x]
  exact ConcreteCategory.congr_hom ((scalarSquare f g j k sq).hom_inv_id_app V) _

private lemma iso_transfer {R : Type u} [CommRing R] {B C D E : ModuleCat.{u} R}
    (i : B ≅ C) (g : B ≅ D) (j : D ≅ E) {x : C} {y : E} {z : B} {w : D}
    (hi : i.inv x = z) (hj : j.hom w = y) :
    (i.symm ≪≫ g ≪≫ j).hom x = y ↔ g.hom z = w := by
  change j.hom (g.hom (i.inv x)) = y ↔ _
  rw [hi, ← hj]
  exact (ConcreteCategory.bijective_of_isIso j.hom).injective.eq_iff

private lemma map_gen {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {V W : ModuleCat.{u} R} (h : V ≅ W) (v : V) :
    ((extSc f).mapIso h).hom (gen f v) = gen f (h.hom v) := rfl

lemma doubleGlue
    {E L O E' L' O' : Type u} [CommRing E] [CommRing L] [CommRing O]
    [CommRing E'] [CommRing L'] [CommRing O']
    (a : E →+* O) (b : L →+* O) (r : O →+* O') (e : E →+* E') (l : L →+* L')
    (i : E' →+* O') (j : L' →+* O') (ha : r.comp a = i.comp e) (hb : r.comp b = j.comp l)
    (V : ModuleCat.{u} E) (W : ModuleCat.{u} L) (g : (extSc a).obj V ≅ (extSc b).obj W)
    (x : V) (v : W) :
    ((((scalarSquare a r e i ha).app V).symm ≪≫ (extSc r).mapIso g ≪≫ (scalarSquare b r l j hb).app W).hom
      (gen i (gen e x)) = gen j (gen l v)) ↔ gen r (g.hom (gen a x)) = gen r (gen b v) := by
  have h := iso_transfer ((scalarSquare a r e i ha).app V) ((extSc r).mapIso g)
    ((scalarSquare b r l j hb).app W) (square_inv_gen a r e i ha x) (square_gen b r l j hb v)
  exact h.trans ((congrArg (fun z => z = gen r (gen b v)) (map_gen r g (gen a x))).to_iff)

lemma lower_congr {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ) {i j : ℕ} (hij : i ≤ j) {x y : V}
    (h : x ≡ y [SMOD powIdeal p j R • (⊤ : Submodule R V)]) :
    x ≡ y [SMOD powIdeal p i R • (⊤ : Submodule R V)] := by
  apply SModEq.sub_mem.mpr
  apply Submodule.smul_mono _ (le_refl (⊤ : Submodule R V)) (SModEq.sub_mem.mp h)
  simpa only [powIdeal, ← Ideal.span_singleton_pow] using
    (Ideal.pow_le_pow_right hij : (Ideal.span {(p : R)}) ^ j ≤ _)

private def towerMatches {E L O : Type u} [CommRing E] [CommRing L] [CommRing O]
    (i : E →+* O) (j : L →+* O) (V : ModuleCat.{u} E) (W : ModuleCat.{u} L)
    (g : (extSc i).obj V ≅ (extSc j).obj W) (x : V) (v : W) : Prop :=
  g.hom (gen i x) = gen j v

section ReductionSquare
variable {E L O E' L' O' : Type u} [CommRing E] [CommRing L] [CommRing O]
    [CommRing E'] [CommRing L'] [CommRing O']
variable (a : E →+* O) (b : L →+* O) (r : O →+* O') (e : E →+* E') (l : L →+* L')
    (i : E' →+* O') (j : L' →+* O') (ha : r.comp a = i.comp e) (hb : r.comp b = j.comp l)
    (V : ModuleCat.{u} E) (W : ModuleCat.{u} L) (g : (extSc a).obj V ≅ (extSc b).obj W)

private def towerSquareIso :=
  ((scalarSquare a r e i ha).app V).symm ≪≫ (extSc r).mapIso g ≪≫ (scalarSquare b r l j hb).app W

private def towerImageLeft (x : V) := g.hom (gen a x)

private def towerImageRight (v : W) := gen b v

private def towerSameReduction {B C : Type u} [CommRing B] [CommRing C]
    (f : B →+* C) (M : ModuleCat.{u} B) (x y : M) : Prop := gen f x = gen f y

private lemma towerSquareMatch (x : V) (v : W)
    (f : (extSc i).obj ((extSc e).obj V) ≅ (extSc j).obj ((extSc l).obj W))
    (hf : f = towerSquareIso a b r e l i j ha hb V W g) :
    towerMatches i j _ _ f (gen e x) (gen l v) ↔
      towerSameReduction r ((extSc b).obj W) (towerImageLeft a b V W g x) (towerImageRight b W v) := by
  subst f
  exact doubleGlue a b r e l i j ha hb V W g x v

end ReductionSquare

section FiniteTuple
variable {B : Type u} [CommRing B] {d : B} {ι : Type u} {T : ι → Type u}
    [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)] {D : FrobData d T}

/-- Equality on one finite chart, with the étale and local modules supplied explicitly. -/
private def towerChartPair (q : ι) (E : ModuleCat.{u} (Localization.Away d))
    (L : ModuleCat.{u} (T q))
    (g : (extSc (etMap d T q)).obj E ≅ (extSc (locMap d T q)).obj L)
    (x : E) (v : L) : Prop :=
  towerMatches (etMap d T q) (locMap d T q) E L g x v

private def towerTuplePair (Y : FrobTuple D) (q : ι) :=
  towerChartPair q Y.obj.et.M (Y.obj.loc q).M (Y.obj.toWeakTuple.glue q)

end FiniteTuple

section FiniteTuple
variable {B : Type u} [CommRing B] {d : B} {ι : Type u} {T : ι → Type u}
    [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)] {D : FrobData d T}
variable {R : Type u} [CommRing R]

private def towerTupleCoord (f : R →+* B) (h : Core d T) (Y : FrobTuple D)
    (z : (res f).obj (frobObject D h Y).M) : Y.obj.et.M := z.val

private lemma towerTupleRange (f : R →+* B) (h : Core d T) (Y : FrobTuple D) (x : Y.obj.et.M) :
    x ∈ Set.range (towerTupleCoord f h Y) ↔ ∀ q, ∃ v, towerTuplePair Y q x v := by
  constructor
  · rintro ⟨z, rfl⟩
    exact z.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

end FiniteTuple

private def towerReducedPair (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :=
  towerChartPair q (reducedEt X k).M (reducedLoc X k q).M (reducedGlue X k q)

private lemma tower_pair_eq (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    towerTuplePair (tupleLevel X k) q = towerReducedPair X k q := rfl

private def towerOrigIso (X : InfFrobTupleCat P) (q : P.Ass) :
    ((P.etOverlap q).obj X.obj.et).M ≅ overlapV X q :=
  ⟨(X.obj.glue q).hom.hom, (X.obj.glue q).inv.hom,
    congrArg WeakFrobMod.Hom.hom (X.obj.glue q).hom_inv_id,
    congrArg WeakFrobMod.Hom.hom (X.obj.glue q).inv_hom_id⟩

private lemma tower_reducedSquare_eq (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    reducedGlue X k q = towerSquareIso (P.etToLocEt q) (P.locToLocEt q) (P.reduceLocEt k q)
      (P.reduceEt k) (Ideal.Quotient.mk (powIdeal p k (P.ALoc q)))
      (etMap (P.dModP k) (P.ALocModP k) q) (locMap (P.dModP k) (P.ALocModP k) q)
      (P.reduceLocEt_comp_etToLocEt k q) (RingHom.ext (P.reduceLocEt_locToLocEt k q))
      X.obj.et.M (X.obj.loc q).M (towerOrigIso X q) := rfl

private lemma tower_imageLeft_eq (X : InfFrobTupleCat P) (q : P.Ass) (x : X.obj.et.M) :
    towerImageLeft (P.etToLocEt q) (P.locToLocEt q) X.obj.et.M (X.obj.loc q).M (towerOrigIso X q) x =
      (left X q x : overlapV X q) := rfl

private lemma tower_imageRight_eq (X : InfFrobTupleCat P) (q : P.Ass) (v : (X.obj.loc q).M) :
    towerImageRight (P.locToLocEt q) (X.obj.loc q).M v = (right X q v : overlapV X q) := rfl

private def towerEtGen (X : InfFrobTupleCat P) (k : ℕ) (x : X.obj.et.M) : (reducedEt X k).M :=
  gen (P.reduceEt k) x

private def towerLocGen (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass)
    (v : (X.obj.loc q).M) : (reducedLoc X k q).M :=
  gen (Ideal.Quotient.mk (powIdeal p k (P.ALoc q))) v

private lemma tower_reducedPair_iff (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass)
    (x : X.obj.et.M) (v : (X.obj.loc q).M) :
    towerReducedPair X k q (towerEtGen X k x) (towerLocGen X k q v) ↔
      towerSameReduction (P.reduceLocEt k q) (overlapV X q)
        (towerImageLeft (P.etToLocEt q) (P.locToLocEt q) X.obj.et.M (X.obj.loc q).M (towerOrigIso X q) x)
        (towerImageRight (P.locToLocEt q) (X.obj.loc q).M v) :=
  towerSquareMatch (P.etToLocEt q) (P.locToLocEt q) (P.reduceLocEt k q) (P.reduceEt k)
    (Ideal.Quotient.mk (powIdeal p k (P.ALoc q))) (etMap (P.dModP k) (P.ALocModP k) q)
    (locMap (P.dModP k) (P.ALocModP k) q) (P.reduceLocEt_comp_etToLocEt k q)
    (RingHom.ext (P.reduceLocEt_locToLocEt k q)) X.obj.et.M (X.obj.loc q).M (towerOrigIso X q)
    x v (reducedGlue X k q) (tower_reducedSquare_eq X k q)

def towerOverlapCongr (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) (x : X.obj.et.M)
    (v : (X.obj.loc q).M) : Prop :=
  (left X q x : overlapV X q) ≡ (right X q v : overlapV X q)
    [SMOD powIdeal p k (P.ALocEt q) • (⊤ : Submodule (P.ALocEt q) (overlapV X q))]

private lemma tower_pair_iff (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass)
    (x : X.obj.et.M) (v : (X.obj.loc q).M) :
    towerTuplePair (tupleLevel X k) q (towerEtGen X k x) (towerLocGen X k q v) ↔
      towerOverlapCongr X k q x v := by
  rw [tower_pair_eq, tower_reducedPair_iff, tower_imageLeft_eq, tower_imageRight_eq]
  exact gen_congr _ _ (P.quotALocEtEquiv k q)
    (P.quotALocEtEquiv_mk k q) (overlapV X q) (left X q x) (right X q v)

private lemma tower_coord_eq (X : InfFrobTupleCat P) (n : ℕ) :
    coord X n = towerTupleCoord (π P n) (Bridge.core P (n+1)) (tupleLevel X (n+1)) := rfl

private lemma tower_loc_surj (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    Function.Surjective (towerLocGen X k q) :=
  gen_surj _ (X.obj.loc q).M Ideal.Quotient.mk_surjective

/-- A reduced étale coordinate belongs to the finite lattice precisely when there is
a local lift congruent to it on each overlap (Ogus.tex 2168, 2180–2183). -/
lemma tower_residue_mem (X : InfFrobTupleCat P) (n : ℕ) (x : X.obj.et.M) :
    residueEt X n x ∈ Set.range (coord X n) ↔
      ∀ q, ∃ v, towerOverlapCongr X (n+1) q x v := by
  rw [tower_coord_eq]
  refine (towerTupleRange (π P n) (Bridge.core P (n+1)) (tupleLevel X (n+1)) (towerEtGen X (n+1) x)).trans ?_
  constructor
  · intro h q
    obtain ⟨w, hw⟩ := h q
    obtain ⟨v, rfl⟩ := tower_loc_surj X (n+1) q w
    exact ⟨v, (tower_pair_iff X (n+1) q x v).mp hw⟩
  · intro h q
    obtain ⟨v, hv⟩ := h q
    exact ⟨_, (tower_pair_iff X (n+1) q x v).mpr hv⟩

end PrimitivePurity.Proof.Infinite.TowerLemmas.TowerAux

namespace PrimitivePurity.Proof.Infinite.TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

private lemma tower_etSurj (X : InfFrobTupleCat P) (n : ℕ) : Function.Surjective (residueEt X n) :=
  gen_surj _ _ ((P.quotAEtEquiv _).surjective.comp Ideal.Quotient.mk_surjective)

private lemma tower_coordInj (X : InfFrobTupleCat P) (n : ℕ) : Function.Injective (coord X n) :=
  fun _ _ h => Subtype.ext h

private lemma tower_residueSmul (X : InfFrobTupleCat P) (n : ℕ) (a : A) (e : X.obj.et.M) :
    residueEt X n (algebraMap A P.AEt a • e) = toLoc (P.dModP (n+1)) (π P n a) • residueEt X n e :=
  (gen_smul _ (algebraMap A P.AEt a) e).trans
    (congrArg (fun c => c • residueEt X n e) (P.reduceEt_algebraMap _ a))

private lemma tower_coordAdd (X : InfFrobTupleCat P) (n : ℕ) (x y : levelRes X n) :
    coord X n (x + y) = coord X n x + coord X n y := rfl

private lemma tower_coordSmul (X : InfFrobTupleCat P) (n : ℕ) (a : A) (x : levelRes X n) :
    coord X n (a • x) = toLoc (P.dModP (n+1)) (π P n a) • coord X n x := rfl

private lemma tower_linearLift {R S : Type u} [CommRing R] [CommRing S]
    (L V : ModuleCat.{u} R) (E : ModuleCat.{u} S) (c : L → E) (f : R → S)
    (hi : Function.Injective c) (ca : ∀ x y, c (x + y) = c x + c y)
    (cs : ∀ (a : R) x, c (a • x) = f a • c x)
    (g : V → E) (hm : ∀ x, g x ∈ Set.range c) (ha : ∀ x y, g (x+y) = g x + g y)
    (hs : ∀ (a : R) x, g (a • x) = f a • g x) :
    ∃ t : V ⟶ L, ∀ x, c (t x) = g x := by
  choose t ht using hm
  refine ⟨ModuleCat.ofHom (X := V) (Y := L)
    { toFun := t
      map_add' := fun x y => hi ((ht _).trans ((ha x y).trans
        ((congrArg₂ (· + ·) (ht x).symm (ht y).symm).trans (ca _ _).symm)))
      map_smul' := fun a x => hi ((ht _).trans ((hs a x).trans
        ((congrArg (f a • ·) (ht x).symm).trans (cs a _).symm))) }, ht⟩

private lemma tower_coordMap (X : InfFrobTupleCat P) (n : ℕ) (V : ModuleCat.{u} A)
    (g : V → residueEtModule X n) (hm : ∀ x, g x ∈ Set.range (coord X n))
    (ha : ∀ x y, g (x + y) = g x + g y)
    (hs : ∀ (a : A) x, g (a • x) = toLoc (P.dModP (n+1)) (π P n a) • g x) :
    ∃ t : V ⟶ levelRes X n, ∀ x, coord X n (t x) = g x :=
  tower_linearLift (levelRes X n) V (residueEtModule X n) (coord X n)
    (fun a => toLoc (P.dModP (n+1)) (π P n a)) (tower_coordInj X n)
    (tower_coordAdd X n) (tower_coordSmul X n) g hm ha hs

private def tower_lift (X : InfFrobTupleCat P) (n : ℕ) (z : levelRes X n) :=
  (tower_etSurj X n (coord X n z)).choose

private lemma tower_lift_spec (X : InfFrobTupleCat P) (n : ℕ) (z : levelRes X n) :
    residueEt X n (tower_lift X n z) = coord X n z := (tower_etSurj X n _).choose_spec

private lemma tower_dropSpec (X : InfFrobTupleCat P) (n : ℕ) (z : levelRes X (n+1)) (e : X.obj.et.M)
    (h : coord X (n+1) z = residueEt X (n+1) e) :
    residueEt X n (tower_lift X (n+1) z) = residueEt X n e :=
  (et_congr X n _ _).mpr (lower_congr p (Nat.le_succ _) ((et_congr X (n+1) _ _).mp
    ((tower_lift_spec X (n+1) z).trans h)))

private lemma tower_dropMem (X : InfFrobTupleCat P) (n : ℕ) (z : levelRes X (n+1)) :
    residueEt X n (tower_lift X (n+1) z) ∈ Set.range (coord X n) := by
  apply (tower_residue_mem X n _).mpr
  have h := (tower_residue_mem X (n+1) _).mp ⟨z, (tower_lift_spec X (n+1) z).symm⟩
  intro q
  obtain ⟨v, hv⟩ := h q
  exact ⟨v, lower_congr p (Nat.le_succ _) hv⟩

end PrimitivePurity.Proof.Infinite.TowerLemmas

namespace PrimitivePurity.Proof.Infinite
open TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

/-- Characterize the adjacent reduction by its étale coordinate on lifts from E. -/
lemma exists_transition (X : InfFrobTupleCat P) (n : ℕ) :
    ∃ t : levelRes X (n+1) ⟶ levelRes X n, ∀ (z : levelRes X (n+1)) (e : X.obj.et.M),
      coord X (n+1) z = residueEt X (n+1) e →
      coord X n (t z) = residueEt X n e := by
  let l := tower_lift X (n+1)
  let g (z : levelRes X (n+1)) := residueEt X n (l z)
  obtain ⟨t, ht⟩ := tower_coordMap X n _ g (tower_dropMem X n) (fun x y =>
    (tower_dropSpec X n (x+y) (l x + l y)
      ((tower_coordAdd X (n+1) x y).trans
        ((congrArg₂ (· + ·) (tower_lift_spec X (n+1) x).symm (tower_lift_spec X (n+1) y).symm).trans
          (gen_add _ _ _).symm))).trans (gen_add _ _ _)) (fun a x =>
    (tower_dropSpec X n (a • x) (algebraMap A P.AEt a • l x)
      ((tower_coordSmul X (n+1) a x).trans
        ((congrArg (_ • ·) (tower_lift_spec X (n+1) x).symm).trans (tower_residueSmul X (n+1) a _).symm))).trans
          (tower_residueSmul X n a _))
  exact ⟨t, fun z e he => (ht z).trans (tower_dropSpec X n z e he)⟩

end PrimitivePurity.Proof.Infinite
end

noncomputable section
universe u
namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

def transition (X : InfFrobTupleCat P) (n : ℕ) := (exists_transition X n).choose

end PrimitivePurity.Proof.Infinite
end

noncomputable section
set_option maxRecDepth 4096
universe u
namespace PrimitivePurity.Proof.Infinite
open TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

lemma exists_reduction (X : InfFrobTupleCat P) (n : ℕ) :
    ∃ t : carrier X ⟶ levelRes X n, ∀ x, coord X n (t x) = residueEt X n (etValue X x) := by
  apply tower_coordMap X n (carrier X) (fun x => residueEt X n (etValue X x))
  · intro x
    apply (tower_residue_mem X n _).mpr
    intro q
    refine ⟨locValue X q x, ?_⟩
    unfold towerOverlapCongr
    rw [show left X q (etValue X x) = right X q (locValue X q x) from x.property q]
    exact SModEq.rfl
  · exact fun x y => gen_add _ _ _
  · exact fun a x => tower_residueSmul X n a _

end PrimitivePurity.Proof.Infinite
end

noncomputable section
universe u
namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

def reduction (X : InfFrobTupleCat P) (n : ℕ) := (exists_reduction X n).choose

lemma reduction_transition (X : InfFrobTupleCat P) (n : ℕ) (x : carrier X) :
    transition X n (reduction X (n+1) x) = reduction X n x := by
  apply Subtype.ext
  exact ((exists_transition X n).choose_spec _ (etValue X x)
    ((exists_reduction X (n+1)).choose_spec x)).trans ((exists_reduction X n).choose_spec x).symm

end PrimitivePurity.Proof.Infinite
end

noncomputable section
set_option maxRecDepth 4096
universe u
namespace PrimitivePurity.Proof.Infinite.TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

private lemma multiple_iff {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V]
    (r : R) (v : V) : v ∈ Ideal.span {r} • (⊤ : Submodule R V) ↔ ∃ w, r • w = v := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

private lemma redRight_inj (X : InfFrobTupleCat P) (n : ℕ) (q : P.Ass) :
    Function.Injective (gen (locMap (P.dModP (n+1)) (P.ALocModP (n+1)) q)
      (V := (reducedLoc X (n+1) q).M)) := by
  let V := (reducedLoc X (n+1) q).M
  let _ : Module.Projective (P.ALocModP (n+1) q) V :=
    ((rawLevel_property X (n+1)).1.2 q).2
  exact Difference.injective_toInvert V (flat_regular V _ (P.isSMulRegular_d_ALocModP _ q))

private lemma congr_multiple {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V]
    (r : R) (x y : V) : x ≡ y [SMOD Ideal.span {r} • (⊤ : Submodule R V)] ↔ ∃ w, r • w = x-y :=
  SModEq.sub_mem.trans (multiple_iff r (x-y))

private lemma congr_res {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (V : ModuleCat.{u} S)
    (p n : ℕ) (x y : (res f).obj V) :
    x ≡ y [SMOD powIdeal p n R • (⊤ : Submodule R ((res f).obj V))] ↔
      (x : V) ≡ (y : V) [SMOD powIdeal p n S • (⊤ : Submodule S V)] := by
  refine (congr_multiple ((p : R)^n) x y).trans (Iff.trans ?_ (congr_multiple ((p : S)^n) (x : V) (y : V)).symm)
  change (∃ w : V, f ((p : R)^n) • w = _) ↔ _
  rw [map_pow, map_natCast]
  rfl

private lemma loc_congr (X : InfFrobTupleCat P) (n : ℕ) (q : P.Ass) (v w : Loc X q) :
    gen (Ideal.Quotient.mk (powIdeal p (n+1) (P.ALoc q))) (V := (X.obj.loc q).M) v =
      gen (Ideal.Quotient.mk (powIdeal p (n+1) (P.ALoc q))) (V := (X.obj.loc q).M) w ↔
      v ≡ w [SMOD powIdeal p (n+1) A • (⊤ : Submodule A (Loc X q))] :=
  (gen_congr (Ideal.Quotient.mk (powIdeal p (n+1) (P.ALoc q))) _ (RingEquiv.refl _) (fun _ => rfl)
    (X.obj.loc q).M v w).trans ((congr_res (algebraMap A (P.ALoc q)) (X.obj.loc q).M p (n+1) v w).symm)

private lemma map_congr_pow {R V W : Type u} [CommRing R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (f : V →ₗ[R] W) (I : Ideal R) {x y : V}
    (h : x ≡ y [SMOD I • (⊤ : Submodule R V)]) : f x ≡ f y [SMOD I • (⊤ : Submodule R W)] := by
  rw [SModEq.sub_mem, ← map_sub]
  exact Submodule.smul_top_le_comap_smul_top I f (SModEq.sub_mem.mp h)

private lemma overlap_congr (X : InfFrobTupleCat P) (q : P.Ass) (k : ℕ) (x y : Overlap X q) :
    x ≡ y [SMOD powIdeal p k A • (⊤ : Submodule A (Overlap X q))] ↔
      (x : overlapV X q) ≡ (y : overlapV X q)
        [SMOD powIdeal p k (P.ALocEt q) • (⊤ : Submodule (P.ALocEt q) (overlapV X q))] :=
  (congr_res (algebraMap A (P.ALoc q)) _ p k x y).trans (congr_res (P.locToLocEt q) _ p k x y)

private lemma right_reflects_congr (X : InfFrobTupleCat P) (n : ℕ) (q : P.Ass) (v w : Loc X q)
    (h : right X q v ≡ right X q w [SMOD powIdeal p (n+1) A • (⊤ : Submodule A (Overlap X q))]) :
    v ≡ w [SMOD powIdeal p (n+1) A • (⊤ : Submodule A (Loc X q))] := by
  let k := n+1
  have ht := (overlap_congr X q k _ _).mp h
  have hred := (gen_congr _ _ (P.quotALocEtEquiv k q) (P.quotALocEtEquiv_mk k q)
    (overlapV X q) (right X q v) (right X q w)).mpr ht
  apply (loc_congr X n q _ _).mp
  apply redRight_inj X n q
  let S := (scalarSquare (P.locToLocEt q) (P.reduceLocEt k q)
    (Ideal.Quotient.mk (powIdeal p k (P.ALoc q))) (locMap (P.dModP k) (P.ALocModP k) q)
    (RingHom.ext (P.reduceLocEt_locToLocEt k q))).hom.app (X.obj.loc q).M
  have gen_eq (t : Loc X q) := square_gen (P.locToLocEt q) (P.reduceLocEt k q)
    (Ideal.Quotient.mk (powIdeal p k (P.ALoc q))) (locMap (P.dModP k) (P.ALocModP k) q)
    (RingHom.ext (P.reduceLocEt_locToLocEt k q)) (V := (X.obj.loc q).M) t
  exact (gen_eq v).symm.trans ((congrArg S hred).trans (gen_eq w))

private lemma ambient_regular (X : InfFrobTupleCat P) (q : P.Ass) :
    IsSMulRegular (Overlap X q) (p : A) := by
  have hP : Module.Projective (P.ALocEt q) (overlapV X q) :=
    (proj_change (P.locToLocEt q) (X.obj.loc q).M ⟨(X.property.2 q).1, (X.property.2 q).2.1⟩).2
  let _ : Module.Flat (P.ALocEt q) (overlapV X q) := @Module.Flat.of_projective _ _ _ _ _ hP
  change IsSMulRegular (overlapV X q) (P.locToLocEt q (algebraMap A (P.ALoc q) (p : A)))
  simpa only [map_natCast] using flat_regular (overlapV X q) _ (P.isSMulRegular_p_ALocEt q)

private lemma reduction_spec (X : InfFrobTupleCat P) (n : ℕ) (x : carrier X) :
    coord X n (reduction X n x) = residueEt X n (etValue X x) :=
  (Infinite.exists_reduction X n).choose_spec x

private lemma kernel_et_congr (X : InfFrobTupleCat P) (n : ℕ) (x : carrier X)
    (h : (reduction X n).hom x = 0) :
    etValue X x ≡ etValue X 0 [SMOD powIdeal p (n+1) A • (⊤ : Submodule A (Et X))] := by
  apply (congr_res (algebraMap A P.AEt) X.obj.et.M p (n+1) _ _).mpr
  apply (et_congr X n _ _).mp
  exact (reduction_spec X n x).symm.trans ((congrArg (coord X n)
    (h.trans (map_zero (reduction X n).hom).symm)).trans (reduction_spec X n 0))

private lemma divide_pair (X : InfFrobTupleCat P) (n : ℕ) (x : carrier X)
    (he : etValue X x ≡ etValue X 0 [SMOD powIdeal p (n+1) A • (⊤ : Submodule A (Et X))]) :
    ∃ y : carrier X, (p : A)^(n+1) • y = x := by
  let r := (p : A) ^ (n+1)
  have integrality (y : carrier X) (q : P.Ass) : left X q (etValue X y) = right X q (locValue X q y) :=
    y.property q
  have hl (q : P.Ass) : locValue X q x ≡ locValue X q 0
      [SMOD powIdeal p (n+1) A • (⊤ : Submodule A (Loc X q))] := by
    apply right_reflects_congr
    exact integrality x q ▸ integrality 0 q ▸ map_congr_pow (left X q).hom _ he
  obtain ⟨e, heDiv⟩ : ∃ e : Et X, r • e = etValue X x := (multiple_iff _ _).mp (SModEq.zero.mp he)
  have localDiv (q : P.Ass) : ∃ v : Loc X q, r • v = locValue X q x :=
    (multiple_iff _ _).mp (SModEq.zero.mp (hl q))
  choose v hv using localDiv
  have compat (q : P.Ass) : left X q e = right X q (v q) := by
    apply (ambient_regular X q).pow (n+1)
    exact ((left X q).hom.map_smul r e).symm.trans ((congrArg (left X q) heDiv).trans
      ((integrality x q).trans ((congrArg (right X q) (hv q).symm).trans ((right X q).hom.map_smul r (v q)))))
  exact ⟨⟨(e, v), compat⟩, Subtype.ext (Prod.ext heDiv (funext hv))⟩

private lemma res_annihilator {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (V : ModuleCat.{u} S) (r : R) (h : f r = 0) (v : (res f).obj V) : r • v = 0 := by
  change f r • (v : V) = 0
  rw [h, zero_smul]

private lemma pow_smul_level_zero (X : InfFrobTupleCat P) (n : ℕ) (y : levelRes X n) :
    (p : A) ^ (n+1) • y = 0 :=
  res_annihilator (π P n) (level X n).M ((p : A) ^ (n+1))
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)) y

end PrimitivePurity.Proof.Infinite.TowerLemmas

namespace PrimitivePurity.Proof.Infinite
open TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

lemma reduction_kernel (X : InfFrobTupleCat P) (n : ℕ) :
    LinearMap.ker (reduction X n).hom = (Ideal.span {(p : A) ^ (n+1)}) • ⊤ := by
  ext x
  rw [LinearMap.mem_ker, multiple_iff]
  constructor
  · exact fun h => divide_pair X n x (kernel_et_congr X n x h)
  · rintro ⟨y, rfl⟩
    exact ((reduction X n).hom.map_smul _ y).trans (pow_smul_level_zero X n _)

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

private lemma complete_smaller {R : Type u} [CommRing R] [IsNoetherianRing R] {I J : Ideal R}
    (hIJ : I ≤ J) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hc : IsAdicComplete J M) (hJ : J ≤ Ring.jacobson R) : IsAdicComplete I M := by
  refine { toIsHausdorff := IsHausdorff.of_le_jacobson I M (hIJ.trans hJ), prec' := ?_ }
  intro f hf
  obtain ⟨l, hl⟩ := hc.toIsPrecomplete.prec (f := f) fun {i j} hij => SModEq.sub_mem.mpr
    (Submodule.smul_mono (pow_le_pow_left' hIJ i) le_rfl (SModEq.sub_mem.mp (hf hij)))
  refine ⟨l, fun k => ?_⟩
  let N := I ^ k • (⊤ : Submodule R M)
  let _ := IsHausdorff.of_le_jacobson J (M ⧸ N) hJ
  apply (IsHausdorff.eq_iff_smodEq (I := J) (x := N.mkQ (f k)) (y := N.mkQ l)).mpr
  intro i
  let j := max k i
  have hk : N.mkQ (f k) = N.mkQ (f j) := hf (le_max_left k i)
  rw [hk, SModEq.sub_mem, ← map_sub]
  exact Submodule.smul_top_le_comap_smul_top (J ^ i) N.mkQ
    (Submodule.pow_smul_top_le J M (le_max_right k i) (SModEq.sub_mem.mp (hl j)))

private lemma limit_of_adjacent {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (p : ℕ)
    (hc : IsAdicComplete (Ideal.span {(p : R)}) V) (v : ℕ → V)
    (hv : ∀ n, v n ≡ v (n+1) [SMOD powIdeal p (n+1) R • (⊤ : Submodule R V)]) :
    ∃ l, ∀ n, v n ≡ l [SMOD powIdeal p (n+1) R • (⊤ : Submodule R V)] := by
  have h (i j : ℕ) (hij : i ≤ j) :
      v i ≡ v j [SMOD powIdeal p i R • (⊤ : Submodule R V)] := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact ih.trans (lower_congr p (Nat.le_succ_of_le hij) (hv j))
  obtain ⟨l, hl⟩ := hc.toIsPrecomplete.prec (f := v) (fun {i j} hij => by
    simpa only [Ideal.span_singleton_pow] using h i j hij)
  exact ⟨l, fun i => (hv i).trans (by simpa only [Ideal.span_singleton_pow] using hl (i+1))⟩

private lemma local_complete (X : InfFrobTupleCat P) (q : P.Ass) :
    IsAdicComplete (Ideal.span {(p : P.ALoc q)}) (X.obj.loc q).M := by
  let S := Localization.AtPrime (q : Ideal A)
  let J := (P.locIdeal q).map (algebraMap S (P.ALoc q))
  let _ := P.isNoetherianRing_ALoc q
  let _ : IsAdicComplete J (P.ALoc q) :=
    AdicCompletion.isAdicComplete_self _ (Submodule.fg_span (Set.Finite.insert _ (Set.finite_singleton _)))
  have hle : Ideal.span {(p : P.ALoc q)} ≤ J := by
    rw [Ideal.span_singleton_le_iff_mem, ← map_natCast (algebraMap S (P.ALoc q)) p]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))
  exact complete_finite_of_inputs _ (complete_smaller hle _ inferInstance (IsAdicComplete.le_jacobson J))
    _ (X.property.2 q).1

private lemma et_complete (X : InfFrobTupleCat P) : IsAdicComplete (Ideal.span {(p : P.AEt)}) X.obj.et.M := by
  let _ := P.isNoetherianRing_away
  let _ : IsNoetherianRing P.AEt := isNoetherianRing_completion _
  exact complete_finite_of_inputs _ P.isAdicComplete_AEt _ X.property.1.1

private lemma separated_levels {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ) (hs : IsHausdorff (Ideal.span {(p : R)}) V) (x y : V)
    (h : ∀ n, x ≡ y [SMOD powIdeal p (n+1) R • (⊤ : Submodule R V)]) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : R)})).mpr
  intro n
  simpa only [Ideal.span_singleton_pow] using lower_congr p (Nat.le_succ n) (h n)

end PrimitivePurity.Proof.Infinite.TowerLemmas

namespace PrimitivePurity.Proof.Infinite
open TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

lemma limit_eq (X : InfFrobTupleCat P) (z : ∀ n, levelRes X n)
    (hz : ∀ n, transition X n (z (n+1)) = z n) :
    ∃! x : carrier X, ∀ n, reduction X n x = z n := by
  choose e he using fun n => tower_etSurj X n (coord X n (z n))
  have step (n : ℕ) : residueEt X n (e n) = residueEt X n (e (n+1)) :=
    (he n).trans ((congrArg (coord X n) (hz n)).symm.trans
      ((Infinite.exists_transition X n).choose_spec _ _ (he (n+1)).symm))
  obtain ⟨v, hv⟩ := limit_of_adjacent p (et_complete X) e (fun n => (et_congr X n _ _).mp (step n))
  have lifts (q : P.Ass) (n : ℕ) := (tower_residue_mem X n (e n)).mp ⟨z n, (he n).symm⟩ q
  choose w hw using lifts
  have locStep (q : P.Ass) (n : ℕ) : w q n ≡ w q (n+1)
      [SMOD powIdeal p (n+1) A • (⊤ : Submodule A (Loc X q))] := by
    apply right_reflects_congr
    have ha := (overlap_congr X q _ _ _).mpr (hw q n)
    have hb := (overlap_congr X q _ _ _).mpr (hw q (n+1))
    have hE := (congr_res (algebraMap A P.AEt) X.obj.et.M p _ _ _).mpr ((et_congr X n _ _).mp (step n))
    exact ha.symm.trans ((map_congr_pow (left X q).hom _ hE).trans (lower_congr p (Nat.le_succ _) hb))
  have localLimit (q : P.Ass) := limit_of_adjacent p (local_complete X q) (w q) fun n =>
    (congr_res (algebraMap A (P.ALoc q)) (X.obj.loc q).M p _ _ _).mp (locStep q n)
  choose l hl using localLimit
  have compat (q : P.Ass) : left X q v = right X q (l q) := by
    let _ := P.isNoetherianRing_ALocAway q
    let _ : IsNoetherianRing (P.ALocEt q) := isNoetherianRing_completion _
    have hO := complete_finite_of_inputs _ (P.isAdicComplete_ALocEt q) (overlapV X q)
      (proj_change (P.locToLocEt q) (X.obj.loc q).M ⟨(X.property.2 q).1, (X.property.2 q).2.1⟩).1
    apply separated_levels p hO.toIsHausdorff (left X q v : overlapV X q) (right X q (l q) : overlapV X q)
    intro n
    apply (overlap_congr X q _ _ _).mp
    have h₁ := (congr_res (algebraMap A P.AEt) X.obj.et.M p _ _ _).mpr (hv n)
    have h₂ := (congr_res (algebraMap A (P.ALoc q)) (X.obj.loc q).M p _ _ _).mpr (hl q n)
    exact (map_congr_pow (left X q).hom _ h₁).symm.trans
      (((overlap_congr X q _ _ _).mpr (hw q n)).trans (map_congr_pow (right X q).hom _ h₂))
  let x : carrier X := ⟨(v, l), compat⟩
  have spec (n : ℕ) : reduction X n x = z n := tower_coordInj X n
    (((Infinite.exists_reduction X n).choose_spec x).trans (((et_congr X n _ _).mpr (hv n).symm).trans (he n)))
  refine ⟨x, spec, fun y hy => etValue_injective X ?_⟩
  apply separated_levels p (et_complete X).toIsHausdorff (etValue X y) (etValue X x)
  intro n
  apply (et_congr X n _ _).mp
  exact ((Infinite.exists_reduction X n).choose_spec y).symm.trans
    ((congrArg (coord X n) ((hy n).trans (spec n).symm)).trans ((Infinite.exists_reduction X n).choose_spec x))

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

private lemma finite_quot_res {R : Type u} [CommRing R] (I : Ideal R)
    (V : ModuleCat.{u} (R ⧸ I)) (h : Module.Finite (R ⧸ I) V) :
    Module.Finite R ((res (Ideal.Quotient.mk I)).obj V) := by
  let W := (res (Ideal.Quotient.mk I)).obj V
  let _ : IsScalarTower R (R ⧸ I) W := ⟨fun a b v => by
    rw [Algebra.smul_def a b]
    exact mul_smul (Ideal.Quotient.mk I a) b (v : V)⟩
  let _ : Module.Finite (R ⧸ I) W := h
  exact Module.Finite.trans (R ⧸ I) W

private lemma finite_lift {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (V W : ModuleCat.{u} R) (f : V ⟶ W) (hf : Module.Finite R W)
    (hc : IsAdicComplete I R) (hs : IsHausdorff I V) (hk : f.hom.ker = I • ⊤) :
    Module.Finite R V := by
  let N := I • (⊤ : Submodule R V)
  have hfin : Module.Finite R (V ⧸ N) := by
    change Module.Finite R (V ⧸ (I • ⊤ : Submodule R V))
    rw [← hk]
    exact Module.Finite.equiv f.hom.quotKerEquivRange.symm
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R (V ⧸ N)
  obtain ⟨t, ht⟩ := Module.projective_lifting_property N.mkQ g N.mkQ_surjective
  let _ : IsAdicComplete I (Fin k → R) :=
    complete_finite_of_inputs I hc (ModuleCat.of R (Fin k → R)) inferInstance
  apply Module.Finite.of_surjective t
  apply surjective_of_mkQ_comp_surjective (I := I)
  exact ht.symm ▸ hg

private lemma complete_at_p (P : OrientedTransversalRegularPrism p A) :
    IsAdicComplete (Ideal.span {(p : A)}) A := by
  let _ := P.regular
  let J := Ideal.span {(p : A), P.d}
  let I := Ideal.span {(p : A)}
  let _ := P.complete
  have hIJ : I ≤ J := by
    change Ideal.span {(p : A)} ≤ J
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  exact complete_smaller hIJ A P.complete (IsAdicComplete.le_jacobson J)

private lemma level_finite (X : InfFrobTupleCat P) (n : ℕ) : Module.Finite (P.ModP (n+1)) (level X n).M := by
  obtain ⟨a, b, hab, h⟩ := exists_height X
  exact (level_height X a b hab h n).2.1.1

private lemma res_level_finite (X : InfFrobTupleCat P) (n : ℕ) : Module.Finite A (levelRes X n) :=
  finite_quot_res (Ideal.span {(p : A) ^ (n+1)}) (level X n).M (level_finite X n)

private lemma span_pow_one_smul {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (r : R) :
    Ideal.span {r ^ (0+1)} • (⊤ : Submodule R V) = Ideal.span {r} • ⊤ :=
  congrArg (fun t : R => Ideal.span {t} • (⊤ : Submodule R V)) (pow_one r)

end PrimitivePurity.Proof.Infinite.TowerLemmas

namespace PrimitivePurity.Proof.Infinite
open TowerLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open TowerAux

/-- Topological Nakayama applied to the finite submodule M/pM of M₁. -/
lemma finite_of_inputs (X : InfFrobTupleCat P) (hc : IsAdicComplete (Ideal.span {(p : A)}) (carrier X))
    (hk : LinearMap.ker (reduction X 0).hom = (Ideal.span {(p : A) ^ (0+1)}) • ⊤) :
    Module.Finite A (carrier X) := by
  let _ := P.regular
  exact finite_lift _ _ _ (reduction X 0) (res_level_finite X 0) (complete_at_p P)
    hc.toIsHausdorff (hk.trans (span_pow_one_smul (p : A)))

end PrimitivePurity.Proof.Infinite
end

noncomputable section
universe u
namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma finite (X : InfFrobTupleCat P) : Module.Finite A (carrier X) :=
  finite_of_inputs X (complete X) (reduction_kernel X 0)

/-! Integral normalization of both finite Frobenius maps before taking limits.
Finite-Frobenius repair of Ogus.tex 2186–2203 (E19). -/
lemma projective_frob (P : OrientedTransversalRegularPrism p A) (hφ : P.φ.Finite) :
    Module.Projective A ((res P.φ).obj (ModuleCat.of A A)) := by
  let := P.regular
  let := P.complete
  have hj : Ideal.span {(p : A)} ≤ Ring.jacobson A := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact IsAdicComplete.le_jacobson (Ideal.span {(p : A), P.d}) (Ideal.subset_span (by simp))
  let _ : Module.Flat A ((res P.φ).obj (ModuleCat.of A A)) :=
    CompletedAway.flat_of_flat_modPow P.φ p hj P.p_regular (fun n _ => P.φModP_flat n)
  let _ : Module.Finite A ((res P.φ).obj (ModuleCat.of A A)) := hφ
  let _ := Module.finitePresentation_of_finite A ((res P.φ).obj (ModuleCat.of A A))
  exact Module.Flat.projective_of_finitePresentation

abbrev pull (P : OrientedTransversalRegularPrism p A) := extSc P.φ

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

/-! The finite-Frobenius repair of Ogus.tex 2186–2203.
Both normalized maps act on integral lattices throughout the inverse limit. -/
private abbrev scalarRight (P : OrientedTransversalRegularPrism p A) :=
  (res P.φ).obj (ModuleCat.of A A)

private def tensorCoord (l : scalarRight P →ₗ[A] A) (V : ModuleCat.{u} A) :
    scalarRight P ⊗[A] V →ₗ[A] V :=
  (TensorProduct.lid A V).toLinearMap.comp (l.rTensor V)

private lemma tensorCoord_map (l : scalarRight P →ₗ[A] A) {V W : ModuleCat.{u} A}
    (f : V ⟶ W) (x : (pull P).obj V) :
    tensorCoord l W ((pull P).map f x) = f (tensorCoord l V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r v => exact (f.hom.map_smul (l r) v).symm
  | add x y hx hy =>
    erw [((pull P).map f).hom.map_add, map_add, hx, hy, (tensorCoord l V).map_add, f.hom.map_add]

/-- Reconstruct a tensor from the coordinates of a finite projective splitting. -/
private lemma tensor_expand {k : ℕ} (v : Fin k → scalarRight P)
    (l : Fin k → scalarRight P →ₗ[A] A) (hl : ∀ r, ∑ i, l i r • v i = r)
    (V : ModuleCat.{u} A) (x : scalarRight P ⊗[A] V) :
    ∑ i, v i ⊗ₜ[A] tensorCoord (l i) V x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    change ∑ i, v i ⊗ₜ[A] (l i r • y) = r ⊗ₜ[A] y
    simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, hl]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

private lemma pull_tower {L : ModuleCat.{u} A} {S : ℕ → ModuleCat.{u} A}
    (r : ∀ n, L ⟶ S n) (q : ∀ n, S (n+1) ⟶ S n)
    (hφ : P.φ.Finite) (hpj : Module.Projective A (scalarRight P))
    (hlim : ∀ (z : ∀ n, S n), (∀ n, q n (z (n+1)) = z n) → ∃! x : L, ∀ n, r n x = z n)
    (z : ∀ n, (pull P).obj (S n)) (hz : ∀ n, (pull P).map (q n) (z (n+1)) = z n) :
    ∃! x : (pull P).obj L, ∀ n, (pull P).map (r n) x = z n := by
  classical
  let _ : Module.Finite A (scalarRight P) := hφ
  obtain ⟨k, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A (scalarRight P)
  let B := Pi.basisFun A (Fin k)
  let v (i : Fin k) := f (B i)
  let l (i : Fin k) := (B.coord i).comp g
  have hl (r : scalarRight P) : ∑ i, l i r • v i = r := by
    calc
      _ = f (∑ i, B.repr (g r) i • B i) := by simp only [map_sum, map_smul]; rfl
      _ = r := (congrArg f (B.sum_repr (g r))).trans (LinearMap.congr_fun hfg r)
  have compat (i : Fin k) (n : ℕ) :
      q n (tensorCoord (l i) _ (z (n+1))) = tensorCoord (l i) _ (z n) :=
    (tensorCoord_map (l i) (q n) _).symm.trans (congrArg (tensorCoord (l i) _) (hz n))
  let C (i : Fin k) := hlim (fun n => tensorCoord (l i) _ (z n)) (compat i)
  let lift (i : Fin k) := (C i).exists.choose
  have proj (i : Fin k) (n : ℕ) : r n (lift i) = tensorCoord (l i) _ (z n) :=
    (C i).exists.choose_spec n
  refine ⟨∑ i, v i ⊗ₜ[A] lift i, ?_, ?_⟩
  · intro n
    erw [map_sum ((pull P).map (r n)).hom]
    change ∑ i, v i ⊗ₜ[A] r n (lift i) = z n
    simpa only [proj] using tensor_expand v l hl _ (z n)
  · intro y hy
    rw [← tensor_expand v l hl _ y]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply (C i).unique _ (proj i)
    intro n
    exact (tensorCoord_map (l i) (r n) y).symm.trans (congrArg (tensorCoord (l i) _) (hy n))

end PrimitivePurity.Proof.Infinite.FrobeniusLemmas

namespace PrimitivePurity.Proof.Infinite
open FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

/-- Pullback of the limit cone is a limit cone. Only integral modules occur here. -/
lemma pull_limit_of_inputs (X : InfFrobTupleCat P) (hφ : P.φ.Finite)
    (hpj : Module.Projective A ((res P.φ).obj (ModuleCat.of A A)))
    (hlim : ∀ (z : ∀ n, levelRes X n), (∀ n, transition X n (z (n+1)) = z n) →
      ∃! x : carrier X, ∀ n, reduction X n x = z n)
    (z : ∀ n, (pull P).obj (levelRes X n))
    (hz : ∀ n, (pull P).map (transition X n) (z (n+1)) = z n) :
    ∃! x : (pull P).obj (carrier X), ∀ n, (pull P).map (reduction X n) x = z n := by
  exact pull_tower (reduction X) (transition X) hφ hpj hlim z hz

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-- For I=(d), identify d^a V and d^b V with V. The two normalized
maps are d^(-a) F and F⁻¹ d^b. Both composites multiply by d^(b-a). -/
structure IntegralPair (P : OrientedTransversalRegularPrism p A) (V : ModuleCat.{u} A) (w : ℕ) where
  forward : (pull P).obj V ⟶ V
  backward : V ⟶ (pull P).obj V
  left_inv_scaled : ∀ x, backward (forward x) = P.d ^ w • x
  right_inv_scaled : ∀ x, forward (backward x) = P.d ^ w • x

def scale {R : Type u} [CommRing R] (r : R) (V : ModuleCat.{u} R) : V ⟶ V := r • 𝟙 V

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct
section Normalization
variable {R : Type u} [CommRing R] {φ : R →+* R} {d : R}
open Difference

/-- The integral Frobenius pullback maps to the localized lattice. -/
private def action (X : WeakFrobMod φ d) :
    ((extSc φ).obj X.M) ⟶ (ModuleCat.restrictScalars (toLoc d)).obj ((invert d).obj X.M) :=
  toInvert d ((extSc φ).obj X.M) ≫ (ModuleCat.restrictScalars (toLoc d)).map
    ((ModuleCat.extendScalarsComp φ (toLoc d)).inv.app X.M ≫ X.frob)

private lemma action_unit (X : WeakFrobMod φ d) (x : X.M) :
    action X (unitTensor φ x) = X.frob (unitTensor (frobToLoc φ d) x) := by
  let e := (ModuleCat.extendScalarsComp φ (toLoc d)).app X.M
  have h := ModuleCat.extendScalarsComp_hom_app_one_tmul φ (toLoc d) X.M x
  exact congrArg X.frob ((congrArg e.inv h.symm).trans
    (ConcreteCategory.congr_hom e.hom_inv_id _))

private lemma span_units {S : Type u} [CommRing S] (g : R →+* S) (M : ModuleCat.{u} R) :
    Submodule.span S (Set.range (unitTensor g (M := M))) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    change S at s
    have h := ModuleCat.ExtendScalars.smul_tmul g s (1 : S) x
    rw [mul_one] at h
    exact h ▸ Submodule.smul_mem _ (s : S) (Submodule.subset_span ⟨x, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

private lemma action_range (X : WeakFrobMod φ d) :
    LinearMap.range (action X).hom = frobImage φ d X := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← span_units φ X.M]
    apply Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr _)
    rintro _ ⟨x, rfl⟩
    change action X (unitTensor φ x) ∈ frobImage φ d X
    rw [action_unit]
    exact Submodule.subset_span ⟨x, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨unitTensor φ x, action_unit X x⟩

private abbrev coeff (d : R) (i : ℤ) : Localization.Away d :=
  ((dUnit d ^ i : (Localization.Away d)ˣ) : Localization.Away d)

private lemma coeff_nat (d : R) (k : ℕ) : coeff d k = toLoc d (d ^ k) := by
  rw [map_pow]
  simp only [coeff, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

private def weighted (V : ModuleCat.{u} R) (d : R) (a : ℤ) :
    V ⟶ (res (toLoc d)).obj ((invert d).obj V) :=
  toInvert d V ≫ (res (toLoc d)).map (scale (coeff d a) _)

private lemma weighted_apply (V : ModuleCat.{u} R) (d : R) (a : ℤ) (v : V) :
    weighted V d a v = coeff d a • (toInvert d V v : (invert d).obj V) := rfl

private lemma weighted_pow (V : ModuleCat.{u} R) (d : R) (a : ℤ) (w : ℕ) (v : V) :
    weighted V d a (d ^ w • v) = weighted V d (a + w) v := by
  rw [weighted_apply, map_smul, weighted_apply]
  change coeff d a • (toLoc d (d ^ w) • (toInvert d V v : (invert d).obj V)) = _
  rw [smul_smul, ← coeff_nat]
  simp only [coeff, zpow_add, Units.val_mul]

private lemma weighted_inj {V : ModuleCat.{u} R} (hd : IsSMulRegular V d) (a : ℤ) :
    Function.Injective (weighted V d a) := by
  intro x y h
  apply injective_toInvert V hd
  exact (dUnit d ^ a).isUnit.smul_left_cancel.mp (show coeff d a • (toInvert d V x : (invert d).obj V) =
    coeff d a • (toInvert d V y : (invert d).obj V) from h)

private lemma factor_range {U V W : ModuleCat.{u} R} (f : U ⟶ W) (g : V ⟶ W)
    (hg : Function.Injective g) (h : ∀ x, f x ∈ LinearMap.range g.hom) :
    ∃ t : U ⟶ V, ∀ x, g (t x) = f x := by
  let t (x : U) := (h x).choose
  have ht (x : U) : g (t x) = f x := (h x).choose_spec
  refine ⟨ModuleCat.ofHom { toFun := t, map_add' := ?_, map_smul' := ?_ }, ht⟩
  · intro x y
    apply hg
    rw [ht, map_add, map_add, ht, ht]
  · intro c x
    apply hg
    change g (t (c • x)) = g (c • t x)
    rw [ht, map_smul, map_smul, ht]

/-- Factor each integral height inclusion through its injective lattice map. -/
private lemma intrinsic_pair (N : WeakFrobMod φ d) (a b : ℤ) (h : HasHeight _ _ N a b)
    (hd : IsSMulRegular ((extSc φ).obj N.M) d) :
    ∃ (f : (extSc φ).obj N.M ⟶ N.M) (g : N.M ⟶ (extSc φ).obj N.M),
      (∀ x, g (f x) = d ^ (b-a).toNat • x) ∧ (∀ x, f (g x) = d ^ (b-a).toNat • x) ∧
      ∀ x, N.frob (unitMap (frobToLoc φ d) _ x) = weighted N.M d a (f (unitMap φ _ x)) := by
  have hi : IsIso N.frob := h.2.1.2
  have hinj : Function.Injective (action N) :=
    (ConcreteCategory.bijective_of_isIso N.frob).1.comp
      ((ConcreteCategory.bijective_of_isIso ((ModuleCat.extendScalarsComp φ (toLoc d)).inv.app N.M)).1.comp
        (injective_toInvert _ hd))
  obtain ⟨f, hf⟩ := factor_range (action N) (weighted N.M d a) (weighted_inj h.2.2.1 a) (by
    intro x
    have hx : action N x ∈ frobImage φ d N := action_range N ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := h.2.2.2.2 _ hx
    exact ⟨y, hy.symm⟩)
  obtain ⟨g, hg⟩ := factor_range (weighted N.M d b) (action N) hinj (by
    intro x
    rw [action_range]
    exact h.2.2.2.1 x)
  have hab := h.1
  have hw : a + ((b-a).toNat : ℤ) = b := by omega
  refine ⟨f, g, ?_, ?_, fun x => (action_unit N x).symm.trans (hf _).symm⟩
  · intro x
    apply hinj
    calc
      _ = weighted N.M d b (f x) := hg _
      _ = weighted N.M d a (d ^ (b-a).toNat • f x) := (congrArg (fun j => weighted N.M d j (f x)) hw.symm).trans (weighted_pow _ d a _ _).symm
      _ = action N (d ^ (b-a).toNat • x) := (congrArg (weighted N.M d a) (f.hom.map_smul _ x).symm).trans (hf _)
  · intro x
    apply weighted_inj h.2.2.1 a
    rw [hf, hg, weighted_pow, hw]

end Normalization

private lemma quotient_comparison (n : ℕ) (V : ModuleCat.{u} (P.ModP (n+1))) :
    IsIso (pullComparison (π P n) (show (π P n).comp P.φ = (P.φModP (n+1)).comp (π P n) from rfl) V) := by
  let r := (p : A) ^ (n+1)
  have hz : π P n r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton r))
  have hb : Function.Bijective (principalQuotMap (π P n) r) := by
    constructor
    · intro x y hxy
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk _ (π P n u) = Ideal.Quotient.mk _ (π P n v) at hxy
      rw [Ideal.Quotient.eq, hz, Ideal.span_singleton_zero, Ideal.mem_bot] at hxy
      exact sub_eq_zero.mp hxy
    · intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨Ideal.Quotient.mk _ u, rfl⟩
  apply pullComparison_twoQuotients P.φ (P.φModP (n+1)) (π P n) _ r hb
  · rw [show P.φ r = r from (map_pow P.φ _ _).trans (congrArg (fun x : A => x ^ (n+1)) (map_natCast P.φ p))]
    exact hb
  · intro v
    rw [hz, zero_smul]

private lemma transport_pair {R : Type u} [CommRing R] (π' : A →+* R) (ψ : R →+* R)
    (sq : π'.comp P.φ = ψ.comp π') (N : WeakFrobMod ψ (π' P.d)) (a b : ℤ)
    (hi : IsIso (pullComparison π' sq N.M))
    (f : (extSc ψ).obj N.M ⟶ N.M) (g : N.M ⟶ (extSc ψ).obj N.M)
    (hgf : ∀ x, g (f x) = π' P.d ^ (b-a).toNat • x)
    (hfg : ∀ x, f (g x) = π' P.d ^ (b-a).toNat • x)
    (hf : ∀ x, N.frob (unitMap (frobToLoc ψ (π' P.d)) _ x) =
      weighted N.M (π' P.d) a (f (unitMap ψ _ x))) :
    ∃ t : IntegralPair P ((res π').obj N.M) (b-a).toNat, ∀ x : N.M,
      N.frob (unitMap (frobToLoc ψ (π' P.d)) _ x) =
        weighted N.M (π' P.d) a (t.forward (unitMap P.φ _ x)) := by
  let κ := pullComparison π' sq N.M
  let _ : IsIso κ := hi
  let F := κ ≫ (res π').map f
  let G := (res π').map g ≫ inv κ
  have left (x) : inv κ (κ x) = x := ConcreteCategory.congr_hom (IsIso.hom_inv_id κ) x
  have right (x) : κ (inv κ x) = x := ConcreteCategory.congr_hom (IsIso.inv_hom_id κ) x
  refine ⟨⟨F,G,?_,?_⟩, ?_⟩
  · intro x
    have hpow : π' P.d ^ (b-a).toNat = π' (P.d ^ (b-a).toNat) := (map_pow _ _ _).symm
    exact (congrArg (fun z : (extSc ψ).obj N.M => inv κ z) (hgf (κ x))).trans
      ((congrArg (fun c : R => inv κ (c • (κ x : (extSc ψ).obj N.M))) hpow).trans
        (((inv κ).hom.map_smul (P.d ^ (b-a).toNat) (κ x)).trans
          (congrArg (fun v => P.d ^ (b-a).toNat • v) (left x))))
  · intro x
    exact (congrArg (fun v : (res π').obj ((extSc ψ).obj N.M) => f v) (right (g x))).trans
      ((hfg x).trans (congrArg (fun c : R => c • (x : N.M)) (map_pow π' P.d (b-a).toNat).symm))
  · intro x
    have hu : κ (unitMap P.φ _ x) = unitMap ψ N.M x := by
      show ((ModuleCat.extendRestrictScalarsAdj P.φ).homEquiv _ _ κ) x = _
      dsimp only [κ, pullComparison]
      rw [Equiv.apply_symm_apply]
      rfl
    change N.frob _ = weighted N.M (π' P.d) a (f (κ (unitMap P.φ _ x)))
    rw [hu]
    exact hf x

private lemma intrinsic_pull_regular (n : ℕ) (V : ModuleCat.{u} (P.ModP n))
    (hd : IsSMulRegular V (P.dModP n)) : IsSMulRegular ((extSc (P.φModP n)).obj V) (P.dModP n) := by
  let d := P.dModP n
  have hp := (Fact.out : p.Prime).pos
  have hr := (Difference.regular_extend _ (P.φModP_flat n) V hd).pow (p^n)
  have he : P.φModP n d ^ (p^n) = d ^ (p * p^n) := (P.φModP_pow_eq n d).trans (pow_mul d p _).symm
  rw [he] at hr
  exact (IsSMulRegular.pow_iff (Nat.mul_pos hp (pow_pos hp n))).mp hr

private lemma quotient_pair (n : ℕ) (N : WeakFrobMod (P.φModP (n+1)) (P.dModP (n+1)))
    (a b : ℤ) (hh : HasHeight _ _ N a b) :
    ∃ t : IntegralPair P ((res (π P n)).obj N.M) (b-a).toNat, ∀ x : N.M,
      N.frob (unitMap (frobToLoc (P.φModP (n+1)) (P.dModP (n+1))) _ x) =
        weighted N.M (P.dModP (n+1)) a (t.forward (unitMap P.φ _ x)) := by
  obtain ⟨f,g,hgf,hfg,hf⟩ := intrinsic_pair N a b hh (intrinsic_pull_regular _ N.M hh.2.2.1)
  exact transport_pair (π P n) (P.φModP (n+1)) rfl N a b (quotient_comparison _ _) f g hgf hfg hf

end PrimitivePurity.Proof.Infinite.FrobeniusLemmas

namespace PrimitivePurity.Proof.Infinite
open FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

/-- Over A/p^k, the pullback of the restricted module agrees with the intrinsic
pullback since φ(p^k) = p^k. The normalization is specified on Frobenius generators. -/
lemma finite_pair_of_inputs (X : InfFrobTupleCat P) (n : ℕ) (a b : ℤ)
    (hh : HasHeight _ _ (level X n) a b) :
    ∃ t : IntegralPair P (levelRes X n) (b-a).toNat, ∀ x : (level X n).M,
      (level X n).frob (unitMap (frobToLoc (P.φModP (n+1)) (P.dModP (n+1))) (level X n).M x) =
        ((dUnit (P.dModP (n+1)) ^ a : (Localization.Away (P.dModP (n+1)))ˣ) : Localization.Away (P.dModP (n+1))) •
          (toInvert (P.dModP (n+1)) (level X n).M (t.forward (unitMap P.φ (levelRes X n) x)) :
            (invert (P.dModP (n+1))).obj (level X n).M) := by
  exact quotient_pair n (level X n) a b hh

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

def finitePair (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (n : ℕ) :=
  (finite_pair_of_inputs X n a b (level_height X a b hab h n)).choose

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

private def forwardValue (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b)
    (n : ℕ) (x : levelRes X n) : levelRes X n :=
  (finitePair X a b hab h n).forward (unitMap P.φ _ x)

private def frobeniusValue (X : InfFrobTupleCat P) (n : ℕ) (x : levelRes X n) :
    (invert (P.dModP (n+1))).obj (level X n).M :=
  (level X n).frob (unitMap (frobToLoc (P.φModP (n+1)) (P.dModP (n+1))) _ x)

private lemma finite_value (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b)
    (h : X.HasHeight a b) (n : ℕ) (x : levelRes X n) :
    frobeniusValue X n x =
      weighted (level X n).M (P.dModP (n+1)) a
        (forwardValue X a b hab h n x) :=
  (Infinite.finite_pair_of_inputs X n a b (level_height X a b hab h n)).choose_spec x

open scoped ChangeOfRings in
private lemma extendScalarsComp_inv_one_tmul {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (V : ModuleCat.{u} R₁) (v : V) :
    (ModuleCat.extendScalarsComp f₁₂ f₂₃).inv.app V
        ((1 : R₃) ⊗ₜ[R₂,f₂₃] ((1 : R₂) ⊗ₜ[R₁,f₁₂] v)) = (1 : R₃) ⊗ₜ[R₁,f₂₃.comp f₁₂] v := by
  have h := ModuleCat.extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ V v
  refine (congrArg ((ModuleCat.extendScalarsComp f₁₂ f₂₃).inv.app V) h.symm).trans ?_
  exact ConcreteCategory.congr_hom
    ((ModuleCat.extendScalarsComp f₁₂ f₂₃).hom_inv_id_app V) _

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]

private abbrev tensorUnit (f : R →+* S) {N : ModuleCat.{u} R} (x : N) : (extSc f).obj N :=
  unitMap f N x

private lemma tensorUnit_cast {f g : R →+* V} (h : f = g) {N : ModuleCat.{u} R} (x : N) :
    (eqToIso (congrArg (fun k : R →+* V => extSc k) h)).hom.app N (tensorUnit f x) =
      tensorUnit g x := by subst g; rfl

-- The iterated base-change comparisons send nested unit tensors to nested unit tensors.
private lemma changePath_unit (f : R →+* S) (g : S →+* V) (f' : R →+* U) (g' : U →+* V)
    (h : g.comp f = g'.comp f') {N : ModuleCat.{u} R} (x : N) :
    let E := (ModuleCat.extendScalarsComp f g).symm ≪≫
      eqToIso (congrArg (fun k : R →+* V => extSc k) h) ≪≫ ModuleCat.extendScalarsComp f' g'
    E.hom.app N (tensorUnit g (tensorUnit f x)) = tensorUnit g' (tensorUnit f' x) := by
  let cast := (eqToIso (congrArg (fun k : R →+* V => extSc k) h)).hom.app N
  let finalMap := (ModuleCat.extendScalarsComp f' g').hom.app N
  exact (congrArg (fun y => finalMap (cast y)) (extendScalarsComp_inv_one_tmul f g N x)).trans
    ((congrArg finalMap (tensorUnit_cast h x)).trans
      (ModuleCat.extendScalarsComp_hom_app_one_tmul f' g' N x))

end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
variable {φ : R →+* R} {ψ : S →+* S} {r : R} {e : S}

private lemma baseChange_value (f : R →+* S) (sq : f.comp φ = ψ.comp f) (he : f r = e)
    (N : WeakFrobMod φ r) (x : N.M) :
    ((WeakFrobMod.baseChange f sq he).obj N).frob
        (tensorUnit (frobToLoc ψ e) (tensorUnit f x)) =
      (baseChangeInvertIso f he).hom.app N.M
        (tensorUnit (locHom f he) (N.frob (tensorUnit (frobToLoc φ r) x))) := by
  let α := (baseChangeFrobIso f sq he).hom.app N.M
  let β := (baseChangeInvertIso f he).hom.app N.M
  have hu : α (tensorUnit (frobToLoc ψ e) (tensorUnit f x)) =
      tensorUnit (locHom f he) (tensorUnit (frobToLoc φ r) x) :=
    changePath_unit _ _ _ _ (locHom_comp_frobToLoc f sq he).symm x
  have structureMap : ((WeakFrobMod.baseChange f sq he).obj N).frob =
      α ≫ (extSc (locHom f he)).map N.frob ≫ β := rfl
  rw [structureMap]
  refine (ModuleCat.comp_apply α ((extSc (locHom f he)).map N.frob ≫ β) _).trans ?_
  refine (ModuleCat.comp_apply ((extSc (locHom f he)).map N.frob) β _).trans ?_
  exact (congrArg (fun y => β ((extSc (locHom f he)).map N.frob y)) hu).trans
    (congrArg β (ModuleCat.ExtendScalars.map_tmul (locHom f he) N.frob 1 _))

private lemma baseChange_integral_value (f : R →+* S) (sq : f.comp φ = ψ.comp f) (he : f r = e)
    (N : WeakFrobMod φ r) (x z : N.M)
    (hz : N.frob (tensorUnit (frobToLoc φ r) x) = tensorUnit (toLoc r) z) :
    ((WeakFrobMod.baseChange f sq he).obj N).frob
        (tensorUnit (frobToLoc ψ e) (tensorUnit f x)) = tensorUnit (toLoc e) (tensorUnit f z) := by
  refine (baseChange_value f sq he N x).trans ?_
  rw [hz]
  exact changePath_unit _ _ _ _ (locHom_comp_toLoc f he) z

end BaseChangeValues

private lemma tensorUnit_surjective {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hs : Function.Surjective f) (V : ModuleCat.{u} R) : Function.Surjective (tensorUnit f (N := V)) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨c, rfl⟩ := hs r
    refine ⟨c • x, ?_⟩
    have h : tensorUnit f (c • x) = f c • tensorUnit f x := (unitMap f V).hom.map_smul c x
    exact h.trans ((ModuleCat.ExtendScalars.smul_tmul f _ 1 x).trans (by rw [mul_one]; rfl))
  | add x y hx hy =>
    obtain ⟨v,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    exact ⟨v+w, (unitMap f V).hom.map_add v w⟩

private lemma residue_surj (X : InfFrobTupleCat P) (n : ℕ) : Function.Surjective (residueEt X n) :=
  tensorUnit_surjective (P.reduceEt (n+1))
    ((P.quotAEtEquiv (n+1)).surjective.comp Ideal.Quotient.mk_surjective) X.obj.et.M

private def etGeneratorUnit (P : OrientedTransversalRegularPrism p A) : P.AEtˣ :=
  ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away P.d) P.d).map
    (algebraMap (Localization.Away P.d) P.AEt)).unit

private lemma etGeneratorUnit_image (n : ℕ) (a : ℤ) :
    P.reduceEt (n+1) ((etGeneratorUnit P ^ a : P.AEtˣ) : P.AEt) = coeff (P.dModP (n+1)) a := by
  let f := Units.map (P.reduceEt (n+1)).toMonoidHom
  have hu : f (etGeneratorUnit P) = dUnit (P.dModP (n+1)) :=
    Units.ext (P.reduceEt_algebraMap (n+1) P.d)
  exact congrArg Units.val ((map_zpow f _ a).trans (congrArg (fun v => v ^ a) hu))

private def unitValue {R : Type u} [CommRing R] {φ : R →+* R} {d : R} (hd : IsUnit d)
    (N : WeakFrobMod φ d) (x : N.M) : N.M :=
  let _ := unit_invert_isIso d hd N.M
  inv (toInvert d N.M) (N.frob (unitMap (frobToLoc φ d) _ x))

private lemma unitValue_eq {R : Type u} [CommRing R] {φ : R →+* R} {d : R}
    (hd : IsUnit d) (N : WeakFrobMod φ d) (x y : N.M)
    (h : N.frob (unitMap (frobToLoc φ d) _ x) = toInvert d N.M y) :
    unitValue hd N x = y := by
  let _ := unit_invert_isIso d hd N.M
  exact (congrArg (fun z : (invert d).obj N.M => inv (toInvert d N.M) z) h).trans
    (ConcreteCategory.congr_hom (IsIso.hom_inv_id (toInvert d N.M)) y)

set_option maxRecDepth 2048 in
private lemma unitValue_change {R S : Type u} [CommRing R] [CommRing S]
    {φ : R →+* R} {ψ : S →+* S} {d : R} {e : S} (f : R →+* S)
    (sq : f.comp φ = ψ.comp f) (he : f d = e) (hd : IsUnit d) (hu : IsUnit e)
    (N : WeakFrobMod φ d) (x : N.M) :
    unitValue hu ((WeakFrobMod.baseChange f sq he).obj N) (unitMap f _ x) =
      unitMap f _ (unitValue hd N x) := by
  let _ := unit_invert_isIso d hd N.M
  have hx : N.frob (unitMap (frobToLoc φ d) _ x) = toInvert d N.M (unitValue hd N x) :=
    (ConcreteCategory.congr_hom (IsIso.inv_hom_id (toInvert d N.M)) _).symm
  exact unitValue_eq hu ((WeakFrobMod.baseChange f sq he).obj N) (tensorUnit f x)
    (tensorUnit f (unitValue hd N x))
    (baseChange_integral_value (φ := φ) (ψ := ψ) (r := d) (e := e) f sq he N x (unitValue hd N x) hx)

private def etNormalizedValue (X : InfFrobTupleCat P) (a : ℤ) (e : X.obj.et.M) : X.obj.et.M :=
  ((etGeneratorUnit P ^ a)⁻¹ : P.AEtˣ) • unitValue (etGeneratorUnit P).isUnit X.obj.et e

private lemma coord_weighted {B : Type u} [CommRing B] {ι : Type u} {d : B}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)]
    (D : FrobData d T) (C : Core d T) (Y : FrobTuple D) (a : ℤ)
    (x y : (frobObject D C Y).M)
    (hxy : (frobObject D C Y).frob (unitMap (frobToLoc D.φB d) _ x) =
      weighted (frobObject D C Y).M d a y) :
    coeff d a • (y.val : Y.obj.et.M) = etFrobValue D Y.obj x.val := by
  let ev := Proof.etEval (underlying Y).obj
  have hy : ev (toInvert d _ y) = y.val := ConcreteCategory.congr_hom (Proof.etEval_unit _) y
  exact (congrArg (fun z : Y.obj.et.M => coeff d a • z) hy.symm).trans
    ((ev.hom.map_smul (coeff d a) _).symm.trans ((congrArg ev hxy.symm).trans
      ((Proof.existsUnique_structure D C Y).exists.choose_spec x)))

private lemma residue_scaled (X : InfFrobTupleCat P) (n : ℕ) (a : ℤ) (v : X.obj.et.M) :
    residueEt X n v = coeff (P.dModP (n+1)) a •
      (residueEt X n (((etGeneratorUnit P ^ a)⁻¹ : P.AEtˣ) • v) : residueEtModule X n) := by
  let u := etGeneratorUnit P ^ a
  let f := P.reduceEt (n+1)
  have h : residueEt X n (u⁻¹ • v) = f (↑u⁻¹) • (residueEt X n v : residueEtModule X n) :=
    (unitMap f X.obj.et.M).hom.map_smul (↑u⁻¹ : P.AEt) v
  rw [h, smul_smul, ← etGeneratorUnit_image, ← map_mul, Units.mul_inv, map_one, one_smul]

private lemma etFrobValue_eq {B : Type u} [CommRing B] {ι : Type u} {d : B}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)]
    (D : FrobData d T) (Y : WeakFrobTuple D) (x : Y.et.M) :
    etFrobValue D Y x = unitValue (IsLocalization.Away.algebraMap_isUnit d) Y.et x := rfl

set_option maxRecDepth 2048 in
private lemma et_value_reduces (X : InfFrobTupleCat P) (n : ℕ) (x : X.obj.et.M) :
    etFrobValue (P.frobData (n+1)) (tupleLevel X (n+1)).obj (residueEt X n x) =
      residueEt X n (unitValue (etGeneratorUnit P).isUnit X.obj.et x) := by
  let k := n+1
  have H := unitValue_change (φ := P.φEt) (ψ := P.φModPLoc k) (d := P.dEt) (e := toLoc (P.dModP k) (P.dModP k))
    (P.reduceEt k) (P.reduceEt_comp_φEt k) (P.reduceEt_algebraMap k P.d) (etGeneratorUnit P).isUnit
    (IsLocalization.Away.algebraMap_isUnit (P.dModP k)) X.obj.et x
  refine (etFrobValue_eq (P.frobData k) (tupleLevel X k).obj (residueEt X n x)).trans ?_
  exact H

private lemma cancel_weight {R : Type u} [CommRing R] {d : R} (a : ℤ)
    {V : ModuleCat.{u} (Localization.Away d)} {x y u v : V}
    (hx : coeff d a • x = u) (hu : u = v) (hy : v = coeff d a • y) : x = y :=
  (dUnit d ^ a).isUnit.smul_left_cancel.mp (hx.trans (hu.trans hy))

private lemma restricted_pull_regular (n : ℕ) (V : ModuleCat.{u} (P.ModP (n+1))) (hd : IsSMulRegular V (P.dModP (n+1))) :
    IsSMulRegular ((pull P).obj ((res (π P n)).obj V)) P.d := by
  let k := n+1
  let κ := pullComparison (π P n) (show (π P n).comp P.φ = (P.φModP k).comp (π P n) from rfl) V
  have : IsIso κ := quotient_comparison n V
  have hr' := intrinsic_pull_regular k V hd
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso κ).1
  apply hr'
  exact (κ.hom.map_smul P.d x).symm.trans ((congrArg κ hxy).trans (κ.hom.map_smul P.d y))

private lemma backward_square {V W : ModuleCat.{u} A} {w : ℕ}
    (F : IntegralPair P V w) (G : IntegralPair P W w) (q : V ⟶ W)
    (hd : IsSMulRegular ((pull P).obj W) P.d)
    (forward : F.forward ≫ q = (pull P).map q ≫ G.forward) :
    F.backward ≫ (pull P).map q = q ≫ G.backward := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have inj : Function.Injective G.forward := by
    intro v y hvy
    apply hd.pow w
    exact (G.left_inv_scaled v).symm.trans ((congrArg G.backward hvy).trans (G.left_inv_scaled y))
  apply inj
  exact (ConcreteCategory.congr_hom forward (F.backward x)).symm.trans
    ((congrArg q (F.right_inv_scaled x)).trans ((q.hom.map_smul _ x).trans (G.right_inv_scaled (q x)).symm))

private lemma forward_square {V W : ModuleCat.{u} A} (f : (pull P).obj V ⟶ V)
    (g : (pull P).obj W ⟶ W) (q : V ⟶ W)
    (h : ∀ x : V, q (f (unitMap P.φ V x)) = g (unitMap P.φ W (q x))) :
    f ≫ q = (pull P).map q ≫ g := ModuleCat.ExtendScalars.hom_ext h

section CompatibilityCoordinates
set_option maxRecDepth 4096

private def restrictedGen {S R : Type u} [CommRing S] [CommRing R] (f : S →+* R)
    {φ : R →+* R} {d : R} (M : WeakFrobMod φ d) (x : (res f).obj M.M) :
    (invert d).obj M.M := M.frob (unitMap (frobToLoc φ d) M.M x)

private def scaleCoordinate {R : Type u} [CommRing R] {d : R}
    (M : ModuleCat.{u} (Localization.Away d)) (a : ℤ) (x : M) : M := coeff d a • x

section
variable {B : Type u} [CommRing B] {ι : Type u} {d : B}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)]
    (D : FrobData d T) (C : Core d T) (Y : FrobTuple D) (f : A →+* B)

private def restrictedCoord (x : (res f).obj (frobObject D C Y).M) : Y.obj.et.M := x.val

private def restrictedWeighted (M : ModuleCat.{u} B) (a : ℤ) (y : (res f).obj M) :
    (invert d).obj M := weighted M d a y

/-- The generator equation implies the corresponding equation after taking coordinates.
Keeping the five functions explicit lets us rewrite their domains before evaluation. -/
private def respectsCoordinate {L U E : Type u} (F W : L → U) (c : L → E)
    (s t : E → E) : Prop := ∀ x y, F x = W y → s (c y) = t (c x)

private lemma restricted_weighted (a : ℤ) :
    respectsCoordinate (restrictedGen f (frobObject D C Y))
      (restrictedWeighted (d := d) f (frobObject D C Y).M a) (restrictedCoord D C Y f)
      (scaleCoordinate Y.obj.et.M a) (etFrobValue D Y.obj) :=
  fun x y h => coord_weighted D C Y a x y h

end

section
variable (X : InfFrobTupleCat P) (n : ℕ)

private lemma restrictedGen_level : restrictedGen (π P n) (level X n) = frobeniusValue X n := rfl

private lemma restrictedCoord_level : restrictedCoord (P.frobData (n+1)) (Bridge.core P (n+1))
    (tupleLevel X (n+1)) (π P n) = coord X n := rfl

private lemma scaleCoordinate_level (a : ℤ) : scaleCoordinate (tupleLevel X (n+1)).obj.et.M a =
    scaleCoordinate (residueEtModule X n) a := rfl

private def levelEtFrob : residueEtModule X n → residueEtModule X n :=
  etFrobValue (P.frobData (n+1)) (tupleLevel X (n+1)).obj

private lemma level_respects_tuple_coordinate (a : ℤ) :
    respectsCoordinate (restrictedGen (π P n) (level X n))
      (restrictedWeighted (d := P.dModP (n+1)) (π P n) (level X n).M a)
      (restrictedCoord (P.frobData (n+1)) (Bridge.core P (n+1)) (tupleLevel X (n+1)) (π P n))
      (scaleCoordinate (tupleLevel X (n+1)).obj.et.M a) (levelEtFrob X n) :=
  restricted_weighted (P.frobData (n+1)) (Bridge.core P (n+1))
    (tupleLevel X (n+1)) (π P n) a

private lemma level_respects_coordinate (a : ℤ) :
    respectsCoordinate (frobeniusValue X n)
      (restrictedWeighted (d := P.dModP (n+1)) (π P n) (level X n).M a) (coord X n)
      (scaleCoordinate (residueEtModule X n) a) (levelEtFrob X n) := by
  rw [← restrictedGen_level X n, ← restrictedCoord_level X n, ← scaleCoordinate_level X n a]
  exact level_respects_tuple_coordinate X n a

private lemma level_weighted_coord (a : ℤ) (x y : levelRes X n)
    (h : frobeniusValue X n x = weighted (level X n).M (P.dModP (n+1)) a y) :
    coeff (P.dModP (n+1)) a • (coord X n y : residueEtModule X n) =
      etFrobValue (P.frobData (n+1)) (tupleLevel X (n+1)).obj (coord X n x) :=
  level_respects_coordinate X n a x y h

end
end CompatibilityCoordinates

set_option maxRecDepth 2048 in
private lemma finite_weighted_value (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b)
    (h : X.HasHeight a b) (n : ℕ) (x : levelRes X n) :
    coeff (P.dModP (n+1)) a • (coord X n (forwardValue X a b hab h n x) : residueEtModule X n) =
      etFrobValue (P.frobData (n+1)) (tupleLevel X (n+1)).obj (coord X n x) :=
  level_weighted_coord X n a x (forwardValue X a b hab h n x) (finite_value X a b hab h n x)

/-- On an étale lift both normalized finite images are reductions of one value. -/
private lemma finite_coord (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b)
    (n : ℕ) (x : levelRes X n) (e : X.obj.et.M) (hx : coord X n x = residueEt X n e) :
    coord X n (forwardValue X a b hab h n x) =
      residueEt X n (etNormalizedValue X a e) :=
  cancel_weight (V := residueEtModule X n) a (finite_weighted_value X a b hab h n x)
    (congrArg (etFrobValue (P.frobData (n+1)) (tupleLevel X (n+1)).obj) hx)
    ((et_value_reduces X n e).trans (residue_scaled X n a (unitValue (etGeneratorUnit P).isUnit X.obj.et e)))

private lemma transition_unit (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b)
    (n : ℕ) (x : levelRes X (n+1)) :
    transition X n (forwardValue X a b hab h (n+1) x) =
      forwardValue X a b hab h n (transition X n x) := by
  obtain ⟨e, he⟩ := residue_surj X (n+1) (coord X (n+1) x)
  have ht := (exists_transition X n).choose_spec
  exact Subtype.ext ((ht _ _ (finite_coord X a b hab h (n+1) x e he.symm)).trans
    (finite_coord X a b hab h n (transition X n x) e (ht x e he.symm)).symm)

end PrimitivePurity.Proof.Infinite.FrobeniusLemmas

namespace PrimitivePurity.Proof.Infinite
open FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

lemma finitePair_compatible (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b)
    (n : ℕ) :
    (finitePair X a b hab h (n+1)).forward ≫ transition X n =
        (pull P).map (transition X n) ≫ (finitePair X a b hab h n).forward ∧
    (finitePair X a b hab h (n+1)).backward ≫ (pull P).map (transition X n) =
        transition X n ≫ (finitePair X a b hab h n).backward := by
  let F := finitePair X a b hab h
  have hf := forward_square (F (n+1)).forward (F n).forward (transition X n) (transition_unit X a b hab h n)
  exact ⟨hf, backward_square _ _ _ (restricted_pull_regular n _ (level_height X a b hab h n).2.2.1) hf⟩

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

private lemma tower_ext {L : ModuleCat.{u} A} {S : ℕ → ModuleCat.{u} A}
    (r : ∀ n, L ⟶ S n) (q : ∀ n, S (n+1) ⟶ S n)
    (hr : ∀ n x, q n (r (n+1) x) = r n x)
    (lim : ∀ (z : ∀ n, S n), (∀ n, q n (z (n+1)) = z n) → ∃! x : L, ∀ n, r n x = z n)
    {x y : L} (hxy : ∀ n, r n x = r n y) : x = y :=
  (lim (fun n => r n y) (fun n => hr n y)).unique hxy (fun _ => rfl)

private lemma lift_maps {L W : ModuleCat.{u} A} {S : ℕ → ModuleCat.{u} A}
    (r : ∀ n, L ⟶ S n) (q : ∀ n, S (n+1) ⟶ S n)
    (lim : ∀ (z : ∀ n, S n), (∀ n, q n (z (n+1)) = z n) → ∃! x : L, ∀ n, r n x = z n)
    (F : ∀ n, W ⟶ S n) (comm : ∀ n x, q n (F (n+1) x) = F n x) :
    ∃ f : W ⟶ L, ∀ n x, r n (f x) = F n x := by
  let E (x : W) := lim (fun n => F n x) (fun n => comm n x)
  let f (x : W) := (E x).exists.choose
  have hf (x : W) : ∀ n, r n (f x) = F n x := (E x).exists.choose_spec
  refine ⟨ModuleCat.ofHom { toFun := f, map_add' := ?_, map_smul' := ?_ }, fun n x => hf x n⟩
  · intro x y
    apply (E (x+y)).unique (hf _)
    intro n
    rw [map_add, hf, hf, map_add]
  · intro c x
    apply (E (c • x)).unique (hf _)
    intro n
    rw [map_smul, hf, map_smul]
    rfl

private lemma pair_limit {L : ModuleCat.{u} A} {S : ℕ → ModuleCat.{u} A}
    (r : ∀ n, L ⟶ S n) (q : ∀ n, S (n+1) ⟶ S n) (cone : ∀ n, r (n+1) ≫ q n = r n)
    {w : ℕ} (F : ∀ n, IntegralPair P (S n) w)
    (hlim : ∀ (z : ∀ n, S n), (∀ n, q n (z (n+1)) = z n) → ∃! x : L, ∀ n, r n x = z n)
    (hpull : ∀ (z : ∀ n, (pull P).obj (S n)), (∀ n, (pull P).map (q n) (z (n+1)) = z n) →
      ∃! x : (pull P).obj L, ∀ n, (pull P).map (r n) x = z n)
    (hc : ∀ n, (F (n+1)).forward ≫ q n = (pull P).map (q n) ≫ (F n).forward ∧
      (F (n+1)).backward ≫ (pull P).map (q n) = q n ≫ (F n).backward) :
    ∃ t : IntegralPair P L w, ∀ n, t.forward ≫ r n = (pull P).map (r n) ≫ (F n).forward ∧
      t.backward ≫ (pull P).map (r n) = r n ≫ (F n).backward := by
  let s (n : ℕ) := (pull P).map (r n)
  let u (n : ℕ) := (pull P).map (q n)
  have pcone (n : ℕ) : s (n+1) ≫ u n = s n := by
    rw [← Functor.map_comp, cone]
  obtain ⟨f, hf⟩ := lift_maps r q hlim (fun n => s n ≫ (F n).forward) (by
    intro n x
    exact (ConcreteCategory.congr_hom (hc n).1 (s (n+1) x)).trans
      (congrArg (F n).forward (ConcreteCategory.congr_hom (pcone n) x)))
  obtain ⟨g, hg⟩ := lift_maps s u hpull (fun n => r n ≫ (F n).backward) (by
    intro n x
    exact (ConcreteCategory.congr_hom (hc n).2 (r (n+1) x)).trans
      (congrArg (F n).backward (ConcreteCategory.congr_hom (cone n) x)))
  refine ⟨⟨f, g, ?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · intro x
    apply tower_ext s u (fun n => ConcreteCategory.congr_hom (pcone n)) hpull
    intro n
    rw [hg, map_smul]
    change (F n).backward (r n (f x)) = _
    rw [hf]
    exact (F n).left_inv_scaled _
  · intro x
    apply tower_ext r q (fun n => ConcreteCategory.congr_hom (cone n)) hlim
    intro n
    rw [hf, map_smul]
    change (F n).forward (s n (g x)) = _
    rw [hg]
    exact (F n).right_inv_scaled _
  · exact ModuleCat.hom_ext (LinearMap.ext (hf n))
  · exact ModuleCat.hom_ext (LinearMap.ext (hg n))

end PrimitivePurity.Proof.Infinite.FrobeniusLemmas

namespace PrimitivePurity.Proof.Infinite
open FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

/-- Take the two limits separately, then test their composites on every projection. -/
lemma limit_pair_of_inputs (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b)
    (hlim : ∀ (z : ∀ n, levelRes X n), (∀ n, transition X n (z (n+1)) = z n) →
      ∃! x : carrier X, ∀ n, reduction X n x = z n)
    (hpull : ∀ (z : ∀ n, (pull P).obj (levelRes X n)),
      (∀ n, (pull P).map (transition X n) (z (n+1)) = z n) →
      ∃! x : (pull P).obj (carrier X), ∀ n, (pull P).map (reduction X n) x = z n)
    (hc : ∀ n, (finitePair X a b hab h (n+1)).forward ≫ transition X n =
        (pull P).map (transition X n) ≫ (finitePair X a b hab h n).forward ∧
      (finitePair X a b hab h (n+1)).backward ≫ (pull P).map (transition X n) =
        transition X n ≫ (finitePair X a b hab h n).backward) :
    ∃ t : IntegralPair P (carrier X) (b-a).toNat, ∀ n,
      t.forward ≫ reduction X n = (pull P).map (reduction X n) ≫ (finitePair X a b hab h n).forward ∧
      t.backward ≫ (pull P).map (reduction X n) = reduction X n ≫ (finitePair X a b hab h n).backward := by
  exact pair_limit (reduction X) (transition X)
    (fun n => ModuleCat.hom_ext (LinearMap.ext (reduction_transition X n))) (finitePair X a b hab h) hlim hpull hc

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

def limitPair (hφ : P.φ.Finite) (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) :=
  (limit_pair_of_inputs X a b hab h (limit_eq X)
    (pull_limit_of_inputs X hφ (projective_frob P hφ) (limit_eq X)) (finitePair_compatible X a b hab h)).choose

def unnormalize {V : ModuleCat.{u} A} {w : ℕ} (t : IntegralPair P V w) (a : ℤ) :
    WeakFrobMod P.φ P.d where
  M := V
  frob := (ModuleCat.extendScalarsComp P.φ (toLoc P.d)).hom.app V ≫
    (invert P.d).map t.forward ≫ scale ((dUnit P.d ^ a : (Localization.Away P.d)ˣ) : Localization.Away P.d)
      ((invert P.d).obj V)

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

private lemma unnormalize_unit {V : ModuleCat.{u} A} {w : ℕ} (t : IntegralPair P V w)
    (a : ℤ) (x : V) :
    (unnormalize t a).frob (unitMap (frobToLoc P.φ P.d) _ x) =
      weighted V P.d a (t.forward (unitMap P.φ _ x)) := by
  exact congrArg (fun y => scale (coeff P.d a) ((invert P.d).obj V) ((invert P.d).map t.forward y))
    (ModuleCat.extendScalarsComp_hom_app_one_tmul P.φ (toLoc P.d) V x)

private lemma localized_scaled {V W : ModuleCat.{u} A} (d : A) (w : ℕ) (f : V ⟶ W) (g : W ⟶ V)
    (h : ∀ x, g (f x) = d ^ w • x) :
    (invert d).map f ≫ (invert d).map g = scale (coeff d w) ((invert d).obj V) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change toInvert d V (g (f x)) = coeff d w • (toInvert d V x : (invert d).obj V)
  rw [h, map_smul, coeff_nat]
  rfl

private lemma unnormalize_iso {V : ModuleCat.{u} A} {w : ℕ} (t : IntegralPair P V w) (a : ℤ) :
    IsIso (unnormalize t a).frob := by
  let f := (invert P.d).map t.forward
  let g := (invert P.d).map t.backward
  have left (x) : g (f x) = coeff P.d w • x :=
    ConcreteCategory.congr_hom (localized_scaled _ _ _ _ t.left_inv_scaled) x
  have right (x) : f (g x) = coeff P.d w • x :=
    ConcreteCategory.congr_hom (localized_scaled _ _ _ _ t.right_inv_scaled) x
  have hf : IsIso f := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨by
    intro x y h
    exact (dUnit P.d ^ (w : ℤ)).isUnit.smul_left_cancel.mp
      ((left x).symm.trans ((congrArg g h).trans (left y))), by
    intro y
    refine ⟨((dUnit P.d ^ (w : ℤ))⁻¹ : (Localization.Away P.d)ˣ) • g y, ?_⟩
    change f (↑((dUnit P.d ^ (w : ℤ))⁻¹) • g y) = y
    exact (f.hom.map_smul (↑((dUnit P.d ^ (w : ℤ))⁻¹) : Localization.Away P.d) _).trans (by
      rw [right, smul_smul, Units.inv_mul, one_smul])⟩
  have hs : IsIso (scale (coeff P.d a) ((invert P.d).obj V)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (MulAction.bijective (dUnit P.d ^ a))
  exact IsIso.comp_isIso' ((ModuleCat.extendScalarsComp _ _).app V).isIso_hom (IsIso.comp_isIso' hf hs)

end PrimitivePurity.Proof.Infinite.FrobeniusLemmas

namespace PrimitivePurity.Proof.Infinite
open FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

lemma unnormalize_height_of_inputs {V : ModuleCat.{u} A} (hfin : Module.Finite A V)
    (hd : IsSMulRegular V P.d) (a b : ℤ) (hab : a ≤ b) (t : IntegralPair P V (b-a).toNat) :
    HasHeight _ _ (unnormalize t a) a b := by
  let N := unnormalize t a
  have ha : action N = t.forward ≫ weighted V P.d a := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    exact (action_unit N x).trans (unnormalize_unit t a x)
  have hw : a + ((b-a).toNat : ℤ) = b := by omega
  refine ⟨hab, ⟨hfin, unnormalize_iso t a⟩, hd, ?_, ?_⟩
  · intro x
    rw [← action_range N, ha]
    refine ⟨t.backward x, ?_⟩
    change weighted V P.d a (t.forward (t.backward x)) = weighted V P.d b x
    exact (congrArg (weighted V P.d a) (t.right_inv_scaled x)).trans
      ((weighted_pow V P.d a _ x).trans (congrArg (fun j => weighted V P.d j x) hw))
  · intro y hy
    rw [← action_range N, ha] at hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨t.forward x, rfl⟩

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

private def limitForwardValue (hφ : P.φ.Finite) (X : InfFrobTupleCat P)
    (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (x : carrier X) : carrier X :=
  (limitPair hφ X a b hab h).forward (unitMap P.φ _ x)

private lemma limit_value (hφ : P.φ.Finite) (X : InfFrobTupleCat P)
    (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (n : ℕ) (x : carrier X) :
    reduction X n (limitForwardValue hφ X a b hab h x) =
      forwardValue X a b hab h n (reduction X n x) :=
  ConcreteCategory.congr_hom (((Infinite.limit_pair_of_inputs X a b hab h (limit_eq X)
    (Infinite.pull_limit_of_inputs X hφ (projective_frob P hφ) (limit_eq X))
    (Infinite.finitePair_compatible X a b hab h)).choose_spec n).1) (unitMap P.φ _ x)

private lemma compare_weights {R : Type u} [CommRing R] {V : ModuleCat.{u} R} {d : R}
    (hd : IsSMulRegular V d) (a c : ℤ) (w : ℕ) (hw : a + (w : ℤ) = c) (x y : V)
    (h : weighted V d a x = weighted V d c y) : x = d ^ w • y := by
  apply weighted_inj hd a
  exact h.trans ((congrArg (fun j => weighted V d j y) hw.symm).trans (weighted_pow V d a w y).symm)

private lemma compare_restricted {R : Type u} [CommRing R] (π' : A →+* R)
    (V : ModuleCat.{u} R) (d : A) (hd : IsSMulRegular V (π' d))
    (a c : ℤ) (w : ℕ) (hw : a + (w : ℤ) = c)
    (x y : (res π').obj V) (z : (invert (π' d)).obj V)
    (hx : z = weighted V (π' d) a x) (hy : z = weighted V (π' d) c y) :
    x = d ^ w • y :=
  (compare_weights hd a c w hw x y (hx.symm.trans hy)).trans
    (congrArg (fun r : R => r • (y : V)) (map_pow π' d w).symm)

private lemma finite_compare (X : InfFrobTupleCat P) (a b c e : ℤ) (hab : a ≤ b) (h : X.HasHeight a b)
    (hce : c ≤ e) (k : X.HasHeight c e) (w : ℕ) (hw : a + (w : ℤ) = c) (n : ℕ) (x : levelRes X n) :
    forwardValue X a b hab h n x =
      P.d ^ w • forwardValue X c e hce k n x :=
  compare_restricted (π P n) (level X n).M P.d (level_height X a b hab h n).2.2.1 a c w hw
    (forwardValue X a b hab h n x)
    (forwardValue X c e hce k n x)
    (frobeniusValue X n x)
    (finite_value X a b hab h n x) (finite_value X c e hce k n x)

private lemma unnormalize_eq {V : ModuleCat.{u} A} {i j : ℕ}
    (F : IntegralPair P V i) (G : IntegralPair P V j) (a c : ℤ) (w : ℕ)
    (hw : a + (w : ℤ) = c)
    (heq : ∀ x : V, F.forward (unitMap P.φ V x) = P.d ^ w • G.forward (unitMap P.φ V x)) :
    unnormalize F a = unnormalize G c := by
  apply congrArg (WeakFrobMod.mk (φ := P.φ) (d := P.d) V)
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let y := G.forward (unitMap P.φ V x)
  exact (unnormalize_unit F a x).trans ((congrArg (weighted V P.d a) (heq x)).trans
    ((weighted_pow V P.d a w y).trans ((congrArg (fun z => weighted V P.d z y) hw).trans
      (unnormalize_unit G c x).symm)))

private lemma compare_limit {L : ModuleCat.{u} A} {S : ℕ → ModuleCat.{u} A}
    (r : ∀ n, L ⟶ S n) (q : ∀ n, S (n+1) ⟶ S n)
    (hr : ∀ n x, q n (r (n+1) x) = r n x)
    (lim : ∀ (z : ∀ n, S n), (∀ n, q n (z (n+1)) = z n) → ∃! x : L, ∀ n, r n x = z n)
    (d : A) (F G : L → L) (f g : ∀ n, S n → S n)
    (hf : ∀ n x, r n (F x) = f n (r n x)) (hg : ∀ n x, r n (G x) = g n (r n x))
    (h : ∀ n x, f n x = d • g n x) (x : L) : F x = d • G x := by
  apply tower_ext r q hr lim
  intro n
  rw [hf, h, map_smul, hg]

/-- After ordering the lower endpoints a single nonnegative power clears both bounds. -/
private lemma interval_ordered (hφ : P.φ.Finite) (X : InfFrobTupleCat P)
    (a b c e : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (hce : c ≤ e) (k : X.HasHeight c e)
    (hac : a ≤ c) :
    unnormalize (limitPair hφ X a b hab h) a = unnormalize (limitPair hφ X c e hce k) c := by
  let w := (c-a).toNat
  have hw : a + (w : ℤ) = c := by dsimp only [w]; omega
  exact unnormalize_eq _ _ a c w hw
    (compare_limit (reduction X) (transition X) (reduction_transition X) (limit_eq X) (P.d ^ w)
      (limitForwardValue hφ X a b hab h) (limitForwardValue hφ X c e hce k)
      (forwardValue X a b hab h) (forwardValue X c e hce k)
      (limit_value hφ X a b hab h) (limit_value hφ X c e hce k)
      (finite_compare X a b c e hab h hce k w hw))

end PrimitivePurity.Proof.Infinite.FrobeniusLemmas

namespace PrimitivePurity.Proof.Infinite
open FrobeniusLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open scoped TensorProduct

/-- Clearing a common power of d and testing all reductions gives interval independence. -/
lemma interval_independent (hφ : P.φ.Finite) (X : InfFrobTupleCat P)
    (a b c e : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (hce : c ≤ e) (k : X.HasHeight c e) :
    unnormalize (limitPair hφ X a b hab h) a = unnormalize (limitPair hφ X c e hce k) c := by
  rcases le_total a c with hac | hca
  · exact interval_ordered hφ X a b c e hab h hce k hac
  · exact (interval_ordered hφ X c e a b hce k hab h hca).symm

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

def object (hφ : P.φ.Finite) (X : InfFrobTupleCat P) : WeakFrobMod P.φ P.d :=
  let a := (exists_height X).choose
  let H := (exists_height X).choose_spec
  unnormalize (limitPair hφ X a H.choose H.choose_spec.1 H.choose_spec.2) a

lemma object_height (hφ : P.φ.Finite) (X : InfFrobTupleCat P) (a b : ℤ)
    (hab : a ≤ b) (h : X.HasHeight a b) : HasHeight _ _ (object hφ X) a b := by
  unfold object
  rw [interval_independent hφ X _ _ a b _ _ hab h]
  exact unnormalize_height_of_inputs (finite X) (regular_d X) a b hab _

lemma object_strong (hφ : P.φ.Finite) (X : InfFrobTupleCat P) : IsFrobenius _ _ (object hφ X) := by
  obtain ⟨a, b, hab, h⟩ := exists_height X
  exact (object_height hφ X a b hab h).2.1

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-! Comparison maps for Theorem 3.29, Ogus.tex 2206–2237.
The quotient of the infinite lattice embeds in the first finite lattice.
The finite evaluation isomorphisms identify the localized map and the maps on the local charts. -/
/-- Clear both denominators in the localization at the product. -/
private lemma saturated_of_division {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : R) (hf : Module.Finite R M) (hx : IsSMulRegular M x) (hy : IsSMulRegular M y)
    (div : ∀ (k l : ℕ) (a b : M), y ^ l • a = x ^ k • b → ∃ v, x ^ k • v = a) :
    IsSaturatedModule R M x y := by
  let T := Submonoid.powers (x * y)
  let f := LocalizedModule.mkLinearMap T M
  have hi : Function.Injective f := (IsLocalizedModule.injective_iff_isRegular T f).2 (by
    rintro ⟨_, n, rfl⟩
    exact (hx.mul hy).pow n)
  have hxy : IsSMulRegular (LocalizedModule T M) (x * y) :=
    IsLocalizedModule.smul_injective f (⟨x * y, 1, pow_one _⟩ : T)
  have hxl : IsSMulRegular (LocalizedModule T M) x := by
    rw [mul_comm] at hxy
    exact hxy.of_mul
  refine ⟨hf, hx, hy, ?_⟩
  rintro z ⟨k, a, ha⟩ ⟨l, b, hb⟩
  change f a = _ at ha
  change f b = _ at hb
  obtain ⟨v, hv⟩ := div k l a b (hi (by rw [map_smul, map_smul, ha, hb, smul_comm]))
  refine ⟨v, (hxl.pow k) ?_⟩
  change x ^ k • f v = _
  rw [← map_smul, hv, ha]

private lemma mem_multiple_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (t : R) (m : M) :
    m ∈ Ideal.span {t} • (⊤ : Submodule R M) ↔ ∃ v, t • v = m := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

end PrimitivePurity.Proof.Infinite.ComparisonsLemmas

namespace PrimitivePurity.Proof.Infinite
open ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-! Saturation and the projection maps, Ogus.tex 2206–2237. -/
lemma local_saturated (X : InfFrobTupleCat P) (q : P.Ass) :
    IsSaturatedModule (P.ALoc q) (X.obj.loc q).M (p : P.ALoc q) (algebraMap A (P.ALoc q) P.d) := by
  let L := (X.obj.loc q).M
  let d := algebraMap A (P.ALoc q) P.d
  let _ : Module.Projective (P.ALoc q) L := (X.property.2 q).2.1
  let := P.regular
  let _ := Module.Flat.trans A (Localization.AtPrime (q : Ideal A)) (P.ALoc q)
  have hd : IsLeftRegular d := P.d_regular.of_flat (S := P.ALoc q)
  have hp : IsLeftRegular (p : P.ALoc q) := P.isSMulRegular_p_ALoc q
  apply saturated_of_division _ _ (X.property.2 q).1
    (Module.Flat.isSMulRegular_of_isRegular ⟨hp, fun {a b} h => hp (by simpa only [mul_comm] using h)⟩)
    (Module.Flat.isSMulRegular_of_isRegular ⟨hd, fun {a b} h => hd (by simpa only [mul_comm] using h)⟩)
  intro k l a b hab
  let I := Ideal.span {(p : P.ALoc q) ^ k}
  have hr : IsSMulRegular (P.ALocModP k q) d := P.isSMulRegular_d_ALocModP k q
  have hq := ((TensorProduct.quotTensorEquivQuotSMul L I).isSMulRegular_congr d).mp (hr.rTensor L)
  apply (mem_multiple_iff _ _).1
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp (hq.pow l)
  rw [hab]
  exact (mem_multiple_iff _ _).2 ⟨b, rfl⟩

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

private lemma regular_restricted {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (V : ModuleCat.{u} S) (r : R) (hr : IsSMulRegular V (f r)) :
    IsSMulRegular ((res f).obj V) r := hr

end PrimitivePurity.Proof.Infinite.ComparisonsLemmas

namespace PrimitivePurity.Proof.Infinite
open ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-- Localize the equalizer at p, d and pd, then intersect inside the common ambient module.
On E the element d is already a unit. -/
lemma saturated_of_inputs (X : InfFrobTupleCat P) (hf : Module.Finite A (carrier X))
    (hp : IsSMulRegular (carrier X) (p : A)) (hd : IsSMulRegular (carrier X) P.d)
    (hl : ∀ q, IsSaturatedModule (P.ALoc q) (X.obj.loc q).M (p : P.ALoc q) (algebraMap A (P.ALoc q) P.d)) :
    IsSaturatedModule A (carrier X) (p : A) P.d := by
  -- The reduction kernels detect divisibility by each power of p.
  apply saturated_of_division _ _ hf hp hd
  intro k l a b hab
  cases k with
  | zero => exact ⟨a, by rw [pow_zero, one_smul]⟩
  | succ n =>
    apply (mem_multiple_iff _ _).1
    rw [← reduction_kernel X n, LinearMap.mem_ker]
    obtain ⟨a₀,b₀,hab₀,h₀⟩ := exists_height X
    have reg : IsSMulRegular (levelRes X n) P.d :=
      regular_restricted (π P n) (level X n).M P.d
        (level_height X a₀ b₀ hab₀ h₀ n).2.2.1
    apply (reg.pow l).right_eq_zero_of_smul
    rw [← (reduction X n).hom.map_smul, hab]
    apply LinearMap.mem_ker.mp
    rw [reduction_kernel]
    exact (mem_multiple_iff _ _).2 ⟨b, rfl⟩

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma saturated (X : InfFrobTupleCat P) : IsSaturatedModule A (carrier X) (p : A) P.d :=
  saturated_of_inputs X (finite X) (regular_p X) (regular_d X) (local_saturated X)

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

private def gen {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {V : ModuleCat.{u} R}
    (x : V) : (extSc f).obj V := unitMap f V x

private lemma comparison_gen_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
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

section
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

end

/-- Identify a module quotient with extension of scalars along a quotient ring presentation. -/
private def quotientTensorEquiv {R S : Type u} [CommRing R] [CommRing S] (I : Ideal R)
    (f : R →+* S) (e : R ⧸ I ≃+* S) (he : ∀ r, e (Ideal.Quotient.mk I r) = f r)
    (V : ModuleCat.{u} R) :
    (V ⧸ (I • (⊤ : Submodule R V))) ≃ ((extSc f).obj V) := by
  letI := f.toAlgebra
  let e' : (R ⧸ I) ≃ₐ[R] S := AlgEquiv.ofCommutes e he
  exact ((TensorProduct.quotTensorEquivQuotSMul V I).symm ≪≫ₗ
    TensorProduct.congr e'.toLinearEquiv (LinearEquiv.refl R V)).toEquiv

private lemma quotientTensorEquiv_mk {R S : Type u} [CommRing R] [CommRing S] (I : Ideal R)
    (f : R →+* S) (e : R ⧸ I ≃+* S) (he : ∀ r, e (Ideal.Quotient.mk I r) = f r)
    (V : ModuleCat.{u} R) (v : V) :
    quotientTensorEquiv I f e he V (Submodule.Quotient.mk v) = gen f v := by
  let := f.toAlgebra
  let e' : (R ⧸ I) ≃ₐ[R] S := AlgEquiv.ofCommutes e he
  let F := TensorProduct.congr e'.toLinearEquiv (LinearEquiv.refl R V)
  have h := congrArg F (TensorProduct.quotTensorEquivQuotSMul_symm_mk (M := (↑V)) I v)
  refine h.trans ?_
  rw [TensorProduct.congr_tmul]
  change TensorProduct.tmul R (e 1) v = _
  rw [map_one]
  rfl

private lemma ideal_compare {R S : Type u} [CommRing R] [CommRing S] (I : Ideal R)
    (f : R →+* S) (e : R ⧸ I ≃+* S)
    (he : ∀ r, e (Ideal.Quotient.mk _ r) = f r) {V W : ModuleCat.{u} R} (g : V ⟶ W) :
    (Function.Injective ((extSc f).map g) → Function.Injective (g.hom.reduceModIdeal I)) ∧
    (Function.Surjective ((extSc f).map g) → Function.Surjective (g.hom.reduceModIdeal I)) := by
  let E := quotientTensorEquiv I f e he
  have comm (x : V ⧸ (I • (⊤ : Submodule R V))) :
      E W (g.hom.reduceModIdeal I x) = (extSc f).map g (E V x) := by
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change E W (Submodule.Quotient.mk (g v)) = (extSc f).map g (E V (Submodule.Quotient.mk v))
    rw [show E W (Submodule.Quotient.mk (g v)) = _ from quotientTensorEquiv_mk ..,
      show E V (Submodule.Quotient.mk v) = _ from quotientTensorEquiv_mk ..]
    rfl
  constructor
  · intro hinj x y h
    exact (E V).injective (hinj ((comm x).symm.trans ((congrArg (E W) h).trans (comm y))))
  · intro hsur y
    obtain ⟨z,hz⟩ := hsur (E W y)
    exact ⟨(E V).symm z, (E W).injective ((comm _).trans (by rwa [Equiv.apply_symm_apply]))⟩

private lemma mod_compare {R S : Type u} [CommRing R] [CommRing S] (t : ℕ)
    (f : R →+* S) (e : R ⧸ Ideal.span {(t : R) ^ 1} ≃+* S)
    (he : ∀ r, e (Ideal.Quotient.mk _ r) = f r) {V W : ModuleCat.{u} R} (g : V ⟶ W) :
    (Function.Injective ((extSc f).map g) → Function.Injective (modMap t g)) ∧
    (Function.Surjective ((extSc f).map g) → Function.Surjective (modMap t g)) := by
  have h := ideal_compare (Ideal.span {(t : R) ^ 1}) f e he g
  let Q (J : Ideal R) := (Function.Injective ((extSc f).map g) → Function.Injective (g.hom.reduceModIdeal J)) ∧
    (Function.Surjective ((extSc f).map g) → Function.Surjective (g.hom.reduceModIdeal J))
  exact (congrArg Q (show Ideal.span {(t : R) ^ 1} = Ideal.span {(t : R)} by rw [pow_one])).mp h

private def transpose {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {V : ModuleCat.{u} R} {W : ModuleCat.{u} S} (g : V ⟶ (res f).obj W) : (extSc f).obj V ⟶ W :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv V W).symm g

private lemma transpose_gen {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {V : ModuleCat.{u} R} {W : ModuleCat.{u} S} (g : V ⟶ (res f).obj W) (x : V) :
    transpose f g (gen f x) = g x :=
  ConcreteCategory.congr_hom (((ModuleCat.extendRestrictScalarsAdj f).homEquiv V W).apply_symm_apply g) x

private def reductionLin (X : InfFrobTupleCat P) :
    (extSc (π P 0)).obj (carrier X) ⟶ (level X 0).M :=
  transpose (π P 0) (V := carrier X) (W := (level X 0).M) (reduction X 0)

private lemma quotient_adjoint_inj {R : Type u} [CommRing R] (I : Ideal R)
    {V : ModuleCat.{u} R} {W : ModuleCat.{u} (R ⧸ I)}
    (g : V ⟶ (res (Ideal.Quotient.mk I)).obj W) (hk : g.hom.ker = I • ⊤) :
    Function.Injective (((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).homEquiv V W).symm g) := by
  let f := Ideal.Quotient.mk I
  let E := quotientTensorEquiv I f (RingEquiv.refl _) (fun _ => rfl) V
  let G := ((ModuleCat.extendRestrictScalarsAdj f).homEquiv V W).symm g
  apply (injective_iff_map_eq_zero G.hom).2
  intro z hz
  obtain ⟨t,rfl⟩ := E.surjective z
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ t
  have unit (w : V) : E (Submodule.Quotient.mk w) = gen f w := quotientTensorEquiv_mk ..
  have hg : G (gen f v) = g v :=
    ConcreteCategory.congr_hom (((ModuleCat.extendRestrictScalarsAdj f).homEquiv V W).apply_symm_apply g) v
  have hmem : v ∈ g.hom.ker := hg.symm.trans ((congrArg G (unit v).symm).trans hz)
  rw [hk] at hmem
  rw [(Submodule.Quotient.mk_eq_zero _).2 hmem]
  change E (Submodule.Quotient.mk (0 : V)) = 0
  exact (unit 0).trans ((unitMap f V).hom.map_zero)

private lemma reductionLin_inj (X : InfFrobTupleCat P)
    (hk : LinearMap.ker (reduction X 0).hom = (Ideal.span {(p : A) ^ (0+1)}) • ⊤) :
    Function.Injective (reductionLin X) := by
  exact quotient_adjoint_inj _ (reduction X 0) hk

private lemma scalarSquare_unit {R B C D : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing D]
    (f : R →+* B) (g : B →+* D) (j : R →+* C) (k : C →+* D)
    (sq : g.comp f = k.comp j) {V : ModuleCat.{u} R} (x : V) :
    (scalarSquare f g j k sq).hom.app V (gen g (gen f x)) = gen k (gen j x) :=
  square_gen f g j k sq x

private lemma reduced_projection_square {R B C D : Type u} [CommRing R] [CommRing B]
    [CommRing C] [CommRing D] (f : R →+* B) (g : B →+* D) (j : R →+* C) (k : C →+* D)
    (sq : g.comp f = k.comp j) {V : ModuleCat.{u} R} {E : ModuleCat.{u} B} {L : ModuleCat.{u} C}
    (a : (extSc f).obj V ⟶ E) (b : (extSc j).obj V ⟶ L)
    (c : (extSc k).obj L ⟶ (extSc g).obj E)
    (hc : ∀ x : V, gen g (a (gen f x)) = c (gen k (b (gen j x)))) :
    (extSc g).map a = (scalarSquare f g j k sq).hom.app V ≫ (extSc k).map b ≫ c := by
  apply double_ext f g
  intro x
  change gen g (a (gen f x)) = c ((extSc k).map b ((scalarSquare _ _ _ _ sq).hom.app V _))
  rw [scalarSquare_unit]
  exact hc x

private lemma adjoint_unit {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B)
    {V : ModuleCat.{u} R} {E : ModuleCat.{u} B} (v : V ⟶ (res f).obj E) (x : V) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv V E).symm v (gen f x) = v x :=
  ConcreteCategory.congr_hom (((ModuleCat.extendRestrictScalarsAdj f).homEquiv V E).apply_symm_apply v) x

private lemma reduced_adjoint_square {R B C D : Type u} [CommRing R] [CommRing B]
    [CommRing C] [CommRing D] (f : R →+* B) (g : B →+* D) (j : R →+* C) (k : C →+* D)
    (sq : g.comp f = k.comp j) {V : ModuleCat.{u} R} {E : ModuleCat.{u} B} {L : ModuleCat.{u} C}
    (a : V ⟶ (res f).obj E) (b : V ⟶ (res j).obj L) (c : (extSc k).obj L ⟶ (extSc g).obj E)
    (v : L → (extSc g).obj E) (hc : ∀ z : L, c (gen k z) = v z)
    (hv : ∀ x : V, v (b x) = gen g (V := E) (a x)) :
    (extSc g).map (((ModuleCat.extendRestrictScalarsAdj f).homEquiv V E).symm a) =
      (scalarSquare f g j k sq).hom.app V ≫
        (extSc k).map (((ModuleCat.extendRestrictScalarsAdj j).homEquiv V L).symm b) ≫ c := by
  apply reduced_projection_square f g j k sq
  intro x
  rw [adjoint_unit, adjoint_unit]
  exact (hv x).symm.trans (hc (b x)).symm

end PrimitivePurity.Proof.Infinite.ComparisonsLemmas

namespace PrimitivePurity.Proof.Infinite.ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096
section FiniteEvaluation
variable {R : Type u} [CommRing R] {ι : Type u} {d : R}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    (D : FrobData d T) (h : Core d T) (Y : FrobTuple D)

private def chartEtEval : (invert d).obj (frobObject D h Y).M ⟶ Y.obj.et.M :=
  Proof.etEval (underlying Y).obj

private lemma chartEtEval_iso : IsIso (chartEtEval D h Y) := by
  let := h.finiteIndex
  exact Proof.etEval_isIso (underlying Y).obj

private def chartCoord (z : (frobObject D h Y).M) : Y.obj.et.M := z.val

private lemma chartEtEval_unit (z : (frobObject D h Y).M) :
    chartEtEval D h Y (gen (toLoc d) z) = chartCoord D h Y z :=
  ConcreteCategory.congr_hom (Proof.etEval_unit (underlying Y).obj) z

private def chartLocEval (i : ι) :
    (extSc (algebraMap R (T i))).obj (frobObject D h Y).M ⟶ (Y.obj.loc i).M :=
  Proof.locEval h (underlying Y) i

private lemma chartLocEval_iso (i : ι) : IsIso (chartLocEval D h Y i) :=
  Proof.locEval_isIso h (underlying Y) i

private def chartLocValue (i : ι) :
    (frobObject D h Y).M ⟶ (res (algebraMap R (T i))).obj (Y.obj.loc i).M :=
  Proof.locValue h (underlying Y) i

private lemma chartLocEval_unit (i : ι) (z : (frobObject D h Y).M) :
    chartLocEval D h Y i (gen (algebraMap R (T i)) z) = chartLocValue D h Y i z :=
  adjoint_unit _ (Proof.locValue h (underlying Y) i) z

include h in
private lemma chartLoc_unit_inj (i : ι) :
    Function.Injective (toInvert (algebraMap R (T i) d) (Y.obj.loc i).M) :=
  locUnit_injective h (underlying Y) i

private lemma chartLoc_value_spec (i : ι) (z : (frobObject D h Y).M) :
    toInvert _ (Y.obj.loc i).M (chartLocValue D h Y i z) =
      (Y.obj.glue i).hom.hom (gen (etMap d T i) (V := Y.obj.et.M) z.val) :=
  locValue_spec h (underlying Y) i z

end FiniteEvaluation

private lemma flat_ext_injective {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.Flat) {V W : ModuleCat.{u} R} (g : V ⟶ W) (hg : Function.Injective g.hom) :
    Function.Injective ((extSc f).map g).hom := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  exact Module.Flat.lTensor_preserves_injective_linearMap g.hom hg (M := S)

private lemma comparison_injective {R : Type u} [CommRing R] {U V W Z : ModuleCat.{u} R}
    (f : U ⟶ V) (g : V ⟶ W) (h : W ⟶ Z) [IsIso f] (hh : IsIso h) (hg : Function.Injective g) :
    Function.Injective (f ≫ g ≫ h) :=
  (ConcreteCategory.bijective_of_isIso h).1.comp (hg.comp (ConcreteCategory.bijective_of_isIso f).1)

private lemma comparison_surjective {R : Type u} [CommRing R] {U V W Z : ModuleCat.{u} R}
    (f : U ⟶ V) (g : V ⟶ W) (h : W ⟶ Z) [IsIso f] (hh : IsIso h) (hg : Function.Surjective g) :
    Function.Surjective (f ≫ g ≫ h) :=
  (ConcreteCategory.bijective_of_isIso h).2.comp (hg.comp (ConcreteCategory.bijective_of_isIso f).2)

/-- Transfer injectivity and surjectivity across the square using the finite evaluation isomorphism. -/
private lemma compare_adjoint {R B C D : Type u} [CommRing R] [CommRing B]
    [CommRing C] [CommRing D] (f : R →+* B) (g : B →+* D) (j : R →+* C) (k : C →+* D)
    (sq : g.comp f = k.comp j) {V : ModuleCat.{u} R} {E : ModuleCat.{u} B} {L : ModuleCat.{u} C}
    (a : V ⟶ (res f).obj E) (b : V ⟶ (res j).obj L)
    (v : L → (extSc g).obj E)
    (hc : ∃ c : (extSc k).obj L ⟶ (extSc g).obj E, IsIso c ∧ ∀ z : L, c (gen k z) = v z)
    (hv : ∀ x : V, v (b x) = gen g (V := E) (a x)) :
    (Function.Injective ((extSc k).map (transpose j b)) → Function.Injective ((extSc g).map (transpose f a))) ∧
    (Function.Surjective ((extSc k).map (transpose j b)) → Function.Surjective ((extSc g).map (transpose f a))) := by
  obtain ⟨c,hi,hu⟩ := hc
  have eqn := reduced_adjoint_square f g j k sq a b c v hu hv
  dsimp only [transpose]
  rw [eqn]
  exact ⟨comparison_injective _ _ c hi, comparison_surjective _ _ c hi⟩

private lemma et_chart_iso {R : Type u} [CommRing R] {ι : Type u} {d : R}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    (D : FrobData d T) (h : Core d T) (Y : FrobTuple D) :
    ∃ c : (invert d).obj (frobObject D h Y).M ⟶ Y.obj.et.M, IsIso c ∧
      ∀ z : (frobObject D h Y).M, c (gen (toLoc d) z) = z.val :=
  ⟨chartEtEval D h Y, chartEtEval_iso D h Y, chartEtEval_unit D h Y⟩

private lemma finite_et_chart (X : InfFrobTupleCat P) (n : ℕ) :
    ∃ c : (invert (P.dModP (n+1))).obj (level X n).M ⟶ residueEtModule X n, IsIso c ∧
      ∀ z : (level X n).M, c (gen (toLoc (P.dModP (n+1))) z) = coord X n z :=
  et_chart_iso (P.frobData (n+1)) (Bridge.core P (n+1)) (tupleLevel X (n+1))

private lemma et_compare (X : InfFrobTupleCat P) :
    (Function.Injective ((invert (P.dModP 1)).map (reductionLin X)) →
      Function.Injective ((extSc (P.reduceEt 1)).map (etEval X))) ∧
    (Function.Surjective ((invert (P.dModP 1)).map (reductionLin X)) →
      Function.Surjective ((extSc (P.reduceEt 1)).map (etEval X))) :=
  compare_adjoint (algebraMap A P.AEt) (P.reduceEt 1) (π P 0) (toLoc (P.dModP 1))
    (RingHom.ext (P.reduceEt_algebraMap 1)) (V := carrier X) (E := X.obj.et.M) (L := (level X 0).M)
    (etValue X) (reduction X 0) (coord X 0) (finite_et_chart X 0) ((exists_reduction X 0).choose_spec)

end PrimitivePurity.Proof.Infinite.ComparisonsLemmas

namespace PrimitivePurity.Proof.Infinite
open ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

lemma et_mod_injective_of_inputs (X : InfFrobTupleCat P)
    (hk : LinearMap.ker (reduction X 0).hom = (Ideal.span {(p : A) ^ (0+1)}) • ⊤) :
    Function.Injective (modMap p (etEval X)) := by
  apply (mod_compare p (P.reduceEt 1) (P.quotAEtEquiv 1) (fun _ => rfl) _).1
  apply (et_compare X).1
  exact flat_ext_injective (toLoc (P.dModP 1)) (RingHom.flat_algebraMap_iff.mpr inferInstance) _ (reductionLin_inj X hk)

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

private lemma localization_surj {R : Type u} [CommRing R] (d : R) {V W : ModuleCat.{u} R}
    (g : V ⟶ W) (r : ℕ) (h : ∀ w : W, ∃ v : V, g v = d ^ r • w) :
    Function.Surjective ((invert d).map g) := by
  let F := (invert d).map g
  obtain ⟨c, hc⟩ := (IsLocalization.Away.algebraMap_isUnit d (S := Localization.Away d)).pow r
  have hg (w : W) : gen (toLoc d) w ∈ F.hom.range := by
    obtain ⟨v, hv⟩ := h w
    refine ⟨(↑(c⁻¹) : Localization.Away d) • gen (toLoc d) v, ?_⟩
    rw [map_smul]
    change _ • gen (toLoc d) (g v) = _
    rw [hv, show gen (toLoc d) (d ^ r • w) = toLoc d (d ^ r) • gen (toLoc d) w from
      (unitMap (toLoc d) W).hom.map_smul _ _, map_pow, ← hc, smul_smul, Units.inv_mul, one_smul]
  intro z
  change z ∈ F.hom.range
  induction z using TensorProduct.inductionOn with
  | tmul s w =>
    have hs := ModuleCat.ExtendScalars.smul_tmul (toLoc d) s 1 w
    rw [@mul_one (Localization.Away d) _ s] at hs
    exact hs ▸ F.hom.range.smul_mem s (hg w)
  | add z w hz hw => exact F.hom.range.add_mem hz hw

private lemma all_multiples (X : InfFrobTupleCat P) (S : Submodule (P.ModP (0+1)) (level X 0).M)
    (hb : ∃ r : ℕ, ∀ y : (level X 0).M, P.dModP (0+1) ^ r • y ∈ S)
    (hl : ∀ z : S, ∃ x : carrier X, reduction X 0 x = z.val) :
    ∃ r : ℕ, ∀ y : (level X 0).M, ∃ x : carrier X,
      reduction X 0 x = (P.dModP (0+1) ^ r • y : (level X 0).M) := by
  obtain ⟨r,hr⟩ := hb
  exact ⟨r, fun y => hl ⟨_, hr y⟩⟩

private lemma reduction_unit (X : InfFrobTupleCat P) :
    unitMap (π P 0) (carrier X) ≫ (res (π P 0)).map (reductionLin X) = reduction X 0 :=
  ((ModuleCat.extendRestrictScalarsAdj (π P 0)).homEquiv (carrier X) (level X 0).M).apply_symm_apply (reduction X 0)

private def applyM {R : Type u} [CommRing R] {V W : ModuleCat.{u} R}
    (g : V ⟶ W) (x : V) : W := g x

private def restrictValue {R B : Type u} [CommRing R] [CommRing B] (j : R →+* B)
    {V : ModuleCat.{u} R} {W : ModuleCat.{u} B}
    (g : V ⟶ (res j).obj W) : V → W := fun x => g x

private def extendedValue {R B : Type u} [CommRing R] [CommRing B] (j : R →+* B)
    {V : ModuleCat.{u} R} {W : ModuleCat.{u} B}
    (g : (extSc j).obj V ⟶ W) : V → W := fun x => g (gen j x)

private lemma unit_values {R B : Type u} [CommRing R] [CommRing B] (j : R →+* B)
    {V : ModuleCat.{u} R} {W : ModuleCat.{u} B}
    (g : (extSc j).obj V ⟶ W) (v : V ⟶ (res j).obj W)
    (hv : unitMap j V ≫ (res j).map g = v) :
    extendedValue j g = restrictValue j v := by
  subst v
  rfl

private def redValue (X : InfFrobTupleCat P) : carrier X → (level X 0).M :=
  restrictValue (π P 0) (V := carrier X) (W := (level X 0).M) (reduction X 0)

/-- The transpose of the first reduction evaluates on a generator by the original reduction. -/
private lemma unit_first (X : InfFrobTupleCat P) :
    extendedValue (π P 0) (reductionLin X) = redValue X :=
  unit_values (π P 0) (reductionLin X) (reduction X 0) (reduction_unit X)

private lemma redValue_apply (X : InfFrobTupleCat P) :
    redValue X = fun x => applyM (reduction X 0) x := rfl

private lemma generator_first (X : InfFrobTupleCat P) (x : carrier X) :
    extendedValue (π P 0) (reductionLin X) x = applyM (reduction X 0) x :=
  congrFun ((unit_first X).trans (redValue_apply X)) x

private lemma chart_lift {P : OrientedTransversalRegularPrism p A} (n : ℕ)
    (V U : ModuleCat.{u} A) (N : WeakFrobMod (P.frobData (n+1)).φB (P.dModP (n+1)))
    (g : (extSc (π P n)).obj V ⟶ N.M) (t : V ⟶ U) (i : N.M → U)
    (hg : ∀ x z, applyM t x = i z → extendedValue (π P n) g x = z)
    (S : Submodule (P.ModP (n+1)) N.M)
    (hb : ∃ r : ℕ, ∀ y : N.M, P.dModP (n+1) ^ r • y ∈ S)
    (hl : ∀ z : S, ∃ x : V, t x = i z.val) :
    Function.Surjective ((invert (P.dModP (n+1))).map g) := by
  obtain ⟨r,hr⟩ := hb
  apply localization_surj _ _ r
  intro y
  obtain ⟨x,hx⟩ := hl ⟨_, hr y⟩
  exact ⟨gen _ x, hg x _ hx⟩

private lemma lift_generator (X : InfFrobTupleCat P) (x : carrier X) (z : (level X 0).M)
    (h : applyM (reduction X 0) x = (z : levelRes X 0)) :
    extendedValue (π P 0) (reductionLin X) x = z :=
  (generator_first X x).trans (congrArg (fun v : levelRes X 0 => (v : (level X 0).M)) h)

private lemma chart_first_surj (X : InfFrobTupleCat P)
    (S : Submodule (P.ModP (0+1)) (level X 0).M)
    (hb : ∃ r : ℕ, ∀ y : (level X 0).M, P.dModP (0+1) ^ r • y ∈ S)
    (hl : ∀ z : S, ∃ x : carrier X, reduction X 0 x = z.val) :
    Function.Surjective ((invert (P.dModP 1)).map (reductionLin X)) :=
  chart_lift 0 (carrier X) (levelRes X 0) (level X 0) (reductionLin X)
    (reduction X 0) (fun z => z) (lift_generator X) S hb hl

end PrimitivePurity.Proof.Infinite.ComparisonsLemmas

namespace PrimitivePurity.Proof.Infinite
open ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

/-- Inverting d makes the liftable submodule S span the whole first lattice.
Identify this localized evaluation with the actual reduction of etEval (`mod_compare`, `et_compare`) and
Theorem 3.23. -/
lemma et_mod_surjective_of_inputs (X : InfFrobTupleCat P) (S : Submodule (P.ModP (0+1)) (level X 0).M)
    (hb : ∃ r : ℕ, ∀ y : (level X 0).M, P.dModP (0+1) ^ r • y ∈ S)
    (hl : ∀ z : S, ∃ x : carrier X, reduction X 0 x = z.val) :
    Function.Surjective (modMap p (etEval X)) := by
  apply (mod_compare p (P.reduceEt 1) (P.quotAEtEquiv 1) (fun _ => rfl) (etEval X)).2
  apply (et_compare X).2
  exact chart_first_surj X S hb hl

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

private abbrev locQuot (P : OrientedTransversalRegularPrism p A) (q : P.Ass) (k : ℕ) :=
  Ideal.Quotient.mk (Ideal.span {(p : P.ALoc q) ^ k})

private lemma scalarSquare_inv_unit {R B C D : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing D]
    (f : R →+* B) (g : B →+* D) (j : R →+* C) (k : C →+* D)
    (sq : g.comp f = k.comp j) {V : ModuleCat.{u} R} (x : V) :
    (scalarSquare f g j k sq).inv.app V (gen k (gen j x)) = gen g (gen f x) := by
  rw [← scalarSquare_unit f g j k sq]
  exact ConcreteCategory.congr_hom ((scalarSquare f g j k sq).hom_inv_id_app V) _

private abbrev overlapV (X : InfFrobTupleCat P) (q : P.Ass) := ((P.locOverlap q).obj (X.obj.loc q)).M

private abbrev locRed (k : ℕ) (q : P.Ass) := Ideal.Quotient.mk (Ideal.span {(p : P.ALoc q) ^ k})

private abbrev etChart (k : ℕ) (q : P.Ass) := etMap (P.dModP k) (P.ALocModP k) q

private abbrev locChart (k : ℕ) (q : P.Ass) := locMap (P.dModP k) (P.ALocModP k) q

private def originalGlue (X : InfFrobTupleCat P) (q : P.Ass) :
    ((P.etOverlap q).obj X.obj.et).M ≅ overlapV X q :=
  ⟨(X.obj.glue q).hom.hom, (X.obj.glue q).inv.hom, congrArg WeakFrobMod.Hom.hom (X.obj.glue q).hom_inv_id,
    congrArg WeakFrobMod.Hom.hom (X.obj.glue q).inv_hom_id⟩

section Transport
variable {E L O E' L' O' : Type u} [CommRing E] [CommRing L] [CommRing O]
    [CommRing E'] [CommRing L'] [CommRing O']
    (a : E →+* O) (b : L →+* O) (r : O →+* O') (e : E →+* E') (l : L →+* L')
    (i : E' →+* O') (j : L' →+* O') (ha : r.comp a = i.comp e) (hb : r.comp b = j.comp l)
    {V : ModuleCat.{u} E} {W : ModuleCat.{u} L} (g : (extSc a).obj V ≅ (extSc b).obj W)

/-- Agreement of two section values on their common chart. -/
private def glued (x : V) (v : W) : Prop :=
  g.hom (gen a x) = gen b v

private def transportIso :
    (extSc i).obj ((extSc e).obj V) ≅ (extSc j).obj ((extSc l).obj W) :=
  ((scalarSquare a r e i ha).app V).symm ≪≫ (extSc r).mapIso g ≪≫ (scalarSquare b r l j hb).app W

/-- Pull the overlap relation back along the two residue maps. -/
private def onResidues {U : Type u} {Z : Type u} (xe : U → V) (yl : Z → W) :
    U → Z → Prop := fun x v => glued a b g (xe x) (yl v)

private lemma compatible_transport (x : V) (v : W) (h : glued a b g x v) :
    onResidues i j (transportIso a b r e l i j ha hb g) (gen e) (gen l) x v := by
  change (scalarSquare b r l j hb).hom.app W
    (((extSc r).map g.hom) ((scalarSquare a r e i ha).inv.app V _)) = _
  rw [scalarSquare_inv_unit, comparison_gen_map, show g.hom (gen a x) = gen b v from h,
    scalarSquare_unit]

end Transport

private def rawPair {B : Type u} [CommRing B] {d : B} {ι : Type u} {T : ι → Type u}
    [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)] (Y : WeakTuple d T) (q : ι)
    (x : Y.et) (v : Y.loc q) : Prop :=
  inOverlap Y q x = gen (locMap d T q) v

private lemma rawPair_eq {B : Type u} [CommRing B] {d : B} {ι : Type u} {T : ι → Type u}
    [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)] (Y : WeakTuple d T) (q : ι) :
    rawPair Y q = glued (etMap d T q) (locMap d T q) (Y.glue q) := rfl

private def chartTransport (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :=
  transportIso (P.etToLocEt q) (P.locToLocEt q) (P.reduceLocEt k q) (P.reduceEt k) (locRed k q)
    (etChart k q) (locChart k q) (P.reduceLocEt_comp_etToLocEt k q) (RingHom.ext (P.reduceLocEt_locToLocEt k q))
    (V := X.obj.et.M) (W := (X.obj.loc q).M) (originalGlue X q)

private lemma rawGlue_presentation (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) :
    (rawLevel X k).toWeakTuple.glue q = chartTransport X k q := rfl

private lemma original_compatible (X : InfFrobTupleCat P) (q : P.Ass) (x : carrier X) :
    glued (P.etToLocEt q) (P.locToLocEt q) (originalGlue X q) (etValue X x) (locValue X q x) :=
  x.property q

private lemma reduced_compatible (X : InfFrobTupleCat P) (k : ℕ) (q : P.Ass) (x : carrier X) :
    onResidues (etChart k q) (locChart k q) (chartTransport X k q)
      (gen (P.reduceEt k) (V := X.obj.et.M)) (gen (locRed k q) (V := (X.obj.loc q).M))
      (etValue X x) (locValue X q x) :=
  compatible_transport (P.etToLocEt q) (P.locToLocEt q) (P.reduceLocEt k q) (P.reduceEt k) (locRed k q)
    (etChart k q) (locChart k q) (P.reduceLocEt_comp_etToLocEt k q) (RingHom.ext (P.reduceLocEt_locToLocEt k q))
    (V := X.obj.et.M) (W := (X.obj.loc q).M) (originalGlue X q) _ _ (original_compatible X q x)

/-- Both scalar-extension squares carry a compatible pair to a compatible pair. -/
private lemma reduced_pair (X : InfFrobTupleCat P) (n : ℕ) (q : P.Ass) (x : carrier X) :
    inOverlap (rawLevel X (n+1)).toWeakTuple q (residueEt X n (etValue X x)) =
      gen (locChart (n+1) q) (V := (reducedLoc X (n+1) q).M)
        (gen (locRed (n+1) q) (V := (X.obj.loc q).M) (locValue X q x)) := by
  let k := n+1
  change rawPair (rawLevel X k).toWeakTuple q _ _
  rw [rawPair_eq, rawGlue_presentation]
  exact reduced_compatible X k q x

private lemma chartLoc_from_overlap {R : Type u} [CommRing R] {ι : Type u} {d : R}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    (D : FrobData d T) (h : Core d T) (Y : FrobTuple D) (q : ι)
    (z : (frobObject D h Y).M) (e : Y.obj.et.M) (l : (Y.obj.loc q).M)
    (he : z.val = e) (hl : inOverlap Y.obj.toWeakTuple q e = gen (locMap d T q) l) :
    chartLocValue D h Y q z = l := by
  apply chartLoc_unit_inj D h Y q
  exact (chartLoc_value_spec D h Y q z).trans ((congrArg (inOverlap Y.obj.toWeakTuple q) he).trans hl)

private def finiteLocCoord (X : InfFrobTupleCat P) (q : P.Ass) (n : ℕ) :
    (level X n).M → (reducedLoc X (n+1) q).M :=
  chartLocValue (P.frobData (n+1)) (Bridge.core P (n+1)) (tupleLevel X (n+1)) q

private lemma locate_coord {R : Type u} [CommRing R] {ι : Type u} {d : R}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    (D : FrobData d T) (h : Core d T) (Y : FrobTuple D) (q : ι) :
    ∃ c : (extSc (algebraMap R (T q))).obj (frobObject D h Y).M ⟶ (Y.obj.loc q).M,
      IsIso c ∧ ∀ z : (frobObject D h Y).M,
        c (gen (algebraMap R (T q)) z) = chartLocValue D h Y q z :=
  ⟨chartLocEval D h Y q, chartLocEval_iso D h Y q, chartLocEval_unit D h Y q⟩

private lemma finite_loc_chart (X : InfFrobTupleCat P) (q : P.Ass) (n : ℕ) :
    ∃ c : (extSc (P.modPMap (n+1) q)).obj (level X n).M ⟶ (extSc (locQuot P q (n+1))).obj (X.obj.loc q).M,
      IsIso c ∧ ∀ z : (level X n).M, c (gen (P.modPMap (n+1) q) z) = finiteLocCoord X q n z :=
  locate_coord (P.frobData (n+1)) (Bridge.core P (n+1)) (tupleLevel X (n+1)) q

private lemma finite_loc_match (X : InfFrobTupleCat P) (q : P.Ass) (n : ℕ) (z : (level X n).M)
    (e : residueEtModule X n) (l : (reducedLoc X (n+1) q).M) :
    coord X n z = e →
    inOverlap (rawLevel X (n+1)).toWeakTuple q e = gen (locChart (n+1) q) l →
    finiteLocCoord X q n z = l :=
  chartLoc_from_overlap (P.frobData (n+1)) (Bridge.core P (n+1)) (tupleLevel X (n+1)) q z e l

/-- Finite evaluation of a reduced section recovers the residue of its local component. -/
private lemma loc_reduction_value (X : InfFrobTupleCat P) (q : P.Ass) (n : ℕ) (x : carrier X) :
    finiteLocCoord X q n (reduction X n x) =
      gen (locQuot P q (n+1)) (V := (X.obj.loc q).M) (locValue X q x) :=
  finite_loc_match X q n (reduction X n x) _ _ ((exists_reduction X n).choose_spec x) (reduced_pair X n q x)

private lemma loc_compare (X : InfFrobTupleCat P) (q : P.Ass) :
    Function.Injective ((extSc (P.modPMap 1 q)).map (reductionLin X)) →
      Function.Injective ((extSc (locQuot P q 1)).map (locEval X q)) :=
  (compare_adjoint (algebraMap A (P.ALoc q)) (locQuot P q 1) (π P 0) (P.modPMap 1 q)
    (RingHom.ext fun _ => rfl) (V := carrier X) (E := (X.obj.loc q).M) (L := (level X 0).M)
    (locValue X q) (reduction X 0) (finiteLocCoord X q 0) (finite_loc_chart X q 0) (loc_reduction_value X q 0)).1

private lemma flat_modPMap (q : P.Ass) : (P.modPMap 1 q).Flat := by
  let := P.regular
  let _ := Module.Flat.trans A (Localization.AtPrime (q : Ideal A)) (P.ALoc q)
  let I := Ideal.span {(p : A) ^ 1}
  let J := I.map (algebraMap A (P.ALoc q))
  have he : J = Ideal.span {(p : P.ALoc q) ^ 1} := by
    exact (Ideal.map_span ..).trans (by rw [Set.image_singleton, map_pow, map_natCast])
  have aux {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Module.Flat R B]
      (K : Ideal R) (L : Ideal B) (h : K.map (algebraMap R B) = L)
      (hle : K ≤ L.comap (algebraMap R B)) : (Ideal.quotientMap L (algebraMap R B) hle).Flat := by
    subst L
    exact RingHom.flat_algebraMap_iff.mpr <| Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B K).toLinearEquiv
  exact aux I _ he _

end PrimitivePurity.Proof.Infinite.ComparisonsLemmas

namespace PrimitivePurity.Proof.Infinite
open ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

lemma loc_mod_injective_of_inputs (X : InfFrobTupleCat P) (q : P.Ass)
    (hk : LinearMap.ker (reduction X 0).hom = (Ideal.span {(p : A) ^ (0+1)}) • ⊤) :
    Function.Injective (modMap p (locEval X q)) := by
  apply (mod_compare p (locQuot P q 1) (RingEquiv.refl _) (fun _ => rfl) _).1
  apply loc_compare X q
  exact flat_ext_injective (P.modPMap 1 q) (flat_modPMap q) _ (reductionLin_inj X hk)

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

open scoped TensorProduct in
lemma finite_extend_of_inputs {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (V : ModuleCat.{u} R) (hf : Module.Finite R V) : Module.Finite S ((extSc f).obj V) := by
  letI := f.toAlgebra
  let _ := hf
  exact inferInstanceAs (Module.Finite S (S ⊗[R] V))

lemma et_complete_of_inputs (X : InfFrobTupleCat P) (hf : Module.Finite A (carrier X)) :
    IsAdicComplete (Ideal.span {(p : P.AEt)}) ((extSc (algebraMap A P.AEt)).obj (carrier X)) := by
  let := P.isNoetherianRing_away
  let _ : IsNoetherianRing P.AEt := isNoetherianRing_completion _
  exact complete_finite_of_inputs _ P.isAdicComplete_AEt _ (finite_extend_of_inputs _ _ hf)

lemma loc_separated_of_inputs (X : InfFrobTupleCat P) (q : P.Ass) (hf : Module.Finite A (carrier X)) :
    IsHausdorff (Ideal.span {(p : P.ALoc q)}) ((extSc (algebraMap A (P.ALoc q))).obj (carrier X)) := by
  let := P.isNoetherianRing_ALoc q
  let _ := finite_extend_of_inputs (algebraMap A (P.ALoc q)) _ hf
  let S := Localization.AtPrime (q : Ideal A)
  let J := (P.locIdeal q).map (algebraMap S (P.ALoc q))
  let _ : IsAdicComplete J (P.ALoc q) := AdicCompletion.isAdicComplete_self _
    (Submodule.fg_span (Set.Finite.insert _ (Set.finite_singleton _)))
  apply IsHausdorff.of_le_jacobson
  rw [Ideal.span_singleton_le_iff_mem]
  apply IsAdicComplete.le_jacobson J
  rw [← map_natCast (algebraMap S (P.ALoc q)) p]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))

lemma et_separated (X : InfFrobTupleCat P) : IsHausdorff (Ideal.span {(p : P.AEt)}) X.obj.et.M := by
  let := P.isNoetherianRing_away
  let _ : IsNoetherianRing P.AEt := isNoetherianRing_completion _
  let _ : Module.Finite P.AEt X.obj.et.M := X.property.1.1
  let := P.isAdicComplete_AEt
  exact IsHausdorff.of_le_jacobson _ _ (IsAdicComplete.le_jacobson _)

lemma et_regular (X : InfFrobTupleCat P) : IsSMulRegular X.obj.et.M (p : P.AEt) := by
  let _ : Module.Projective P.AEt X.obj.et.M := X.property.1.2.1
  have hr : IsLeftRegular (p : P.AEt) := P.isSMulRegular_p_AEt
  exact Module.Flat.isSMulRegular_of_isRegular ⟨hr, fun {x y} h => hr (by simpa only [mul_comm] using h)⟩

lemma loc_regular (X : InfFrobTupleCat P) (q : P.Ass) : IsSMulRegular (X.obj.loc q).M (p : P.ALoc q) := by
  let _ : Module.Projective (P.ALoc q) (X.obj.loc q).M := (X.property.2 q).2.1
  have hr : IsLeftRegular (p : P.ALoc q) := P.isSMulRegular_p_ALoc q
  exact Module.Flat.isSMulRegular_of_isRegular ⟨hr, fun {x y} h => hr (by simpa only [mul_comm] using h)⟩

lemma et_isIso_of_inputs (X : InfFrobTupleCat P) (hu : Function.Surjective (modMap p (etEval X))) :
    IsIso (etEval X) := by
  have hc := et_complete_of_inputs X (finite X)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨injective_of_inputs p _ hc.toIsHausdorff (et_regular X) (et_mod_injective_of_inputs X (reduction_kernel X 0)),
     surjective_of_inputs p _ hc (et_separated X) hu⟩

lemma loc_injective (X : InfFrobTupleCat P) (q : P.Ass) : Function.Injective (locEval X q).hom :=
  injective_of_inputs p _ (loc_separated_of_inputs X q (finite X)) (loc_regular X q)
    (loc_mod_injective_of_inputs X q (reduction_kernel X 0))

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096
section FrobeniusValues
variable {R S : Type u} [CommRing R] [CommRing S]

private lemma gen_smul (f : R →+* S) {V : ModuleCat.{u} R} (r : R) (x : V) :
    gen f (r • x) = f r • gen f x := (unitMap f V).hom.map_smul r x

end FrobeniusValues

section FrobeniusValues
variable {R S : Type u} [CommRing R] [CommRing S]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}

/-- The map on already-localized elements induced by a base change. -/
private def locGen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (z : (invert r).obj V) : (invert s).obj ((extSc f).obj V) :=
  (baseChangeInvertIso f he).hom.app V (gen (locHom f he) z)

private lemma locGen_gen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R} (v : V) :
    locGen f he (gen (toLoc r) v) = gen (toLoc s) (gen f v) :=
  square_gen _ _ _ _ (locHom_comp_toLoc f he) v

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
    ((congrArg (fun z => (extSc k).map N.frob z) e).trans (comparison_gen_map k N.frob v))

private abbrev weight (r : R) (a : ℤ) : Localization.Away r :=
  ((dUnit r ^ a : (Localization.Away r)ˣ) : Localization.Away r)

/-- The normalized Frobenius of x is represented by y before inverting the distinguished element. -/
private def value (N : WeakFrobMod φ r) (a : ℤ) (x y : N.M) : Prop :=
  N.frob (gen (frobToLoc φ r) x) = weight r a • gen (toLoc r) y

private lemma weight_map (f : R →+* S) (h : f r = s) (a : ℤ) :
    locHom f h (weight r a) = weight s a := by
  let F := Units.map (locHom f h).toMonoidHom
  have hu : F (dUnit r) = dUnit s := Units.ext ((RingHom.congr_fun (locHom_comp_toLoc f h) r).trans
    (congrArg (toLoc s) h))
  exact congrArg Units.val ((map_zpow F _ a).trans (congrArg (fun u => u ^ a) hu))

private lemma value_change (f : R →+* S) (hf : f.comp φ = ψ.comp f) (he : f r = s)
    (N : WeakFrobMod φ r) (a : ℤ) {x y : N.M} (h : value N a x y) :
    value ((WeakFrobMod.baseChange f hf he).obj N) a (gen f x) (gen f y) := by
  unfold value at h ⊢
  refine (changed_frob_gen f hf he N x).trans ?_
  rw [h, locGen_smul, weight_map, locGen_gen]
  rfl

private lemma value_map {N W : WeakFrobMod φ r} (g : N ⟶ W)
    (a : ℤ) {x y : N.M} (h : value N a x y) : value W a (g.hom x) (g.hom y) := by
  have hg := ConcreteCategory.congr_hom g.comm (gen (frobToLoc φ r) x)
  change W.frob (gen _ (g.hom x)) = (invert r).map g.hom (N.frob (gen _ x)) at hg
  change _ = weight r a • gen (toLoc r) (g.hom y)
  rw [hg, show N.frob _ = _ from h, map_smul]
  rfl

private lemma comm_of_values (f : R →+* S) (hf : f.comp φ = ψ.comp f) (he : f r = s)
    (N : WeakFrobMod φ r) (W : WeakFrobMod ψ s)
    (g : (extSc f).obj N.M ⟶ W.M) (a : ℤ) (h : ∀ x : N.M, ∃ y : N.M, value N a x y ∧
      value W a (g (gen f x)) (g (gen f y))) :
    (frobPullbackInvert ψ s).map g ≫ W.frob =
      ((WeakFrobMod.baseChange f hf he).obj N).frob ≫ (invert s).map g := by
  apply double_ext f (frobToLoc ψ s)
  intro x
  obtain ⟨y, hxy, hw⟩ := h x
  let U := (WeakFrobMod.baseChange f hf he).obj N
  change W.frob (gen _ (g (gen f x))) = (invert s).map g (U.frob (gen _ (gen f x)))
  refine hw.trans (Eq.symm ?_)
  exact (congrArg ((invert s).map g) (value_change f hf he N a hxy)).trans
    (((invert s).map g).hom.map_smul (weight s a) _)

private lemma value_unique (N : WeakFrobMod φ r) (hi : Function.Injective (toInvert r N.M))
    {a : ℤ} {x y z : N.M} (hy : value N a x y) (hz : value N a x z) : y = z :=
  hi (((dUnit r ^ a).isUnit.smul_left_cancel).mp (hy.symm.trans hz))

end FrobeniusValues

private lemma limit_forward_value (hφ : P.φ.Finite) (X : InfFrobTupleCat P)
    (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (x : carrier X) :
    let t := limitPair hφ X a b hab h
    value (unnormalize t a) a x (t.forward (gen P.φ x)) := by
  let t := limitPair hφ X a b hab h
  exact congrArg (fun y => scale (weight P.d a) ((invert P.d).obj (carrier X)) ((invert P.d).map t.forward y))
    (ModuleCat.extendScalarsComp_hom_app_one_tmul P.φ (toLoc P.d) (carrier X) x)

private lemma normalized_reduction (hφ : P.φ.Finite) (X : InfFrobTupleCat P)
    (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (n : ℕ) (x : carrier X) :
    reduction X n ((limitPair hφ X a b hab h).forward (gen P.φ x)) =
      (finitePair X a b hab h n).forward (gen P.φ (V := levelRes X n) (reduction X n x)) :=
  ConcreteCategory.congr_hom (((limit_pair_of_inputs X a b hab h (limit_eq X)
    (pull_limit_of_inputs X hφ (projective_frob P hφ) (limit_eq X))
    (finitePair_compatible X a b hab h)).choose_spec n).1) (gen P.φ x)

private lemma finite_forward_value (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b)
    (h : X.HasHeight a b) (n : ℕ) (x : levelRes X n) :
    value (level X n) a x ((finitePair X a b hab h n).forward (gen P.φ (V := levelRes X n) x)) :=
  (finite_pair_of_inputs X n a b (level_height X a b hab h n)).choose_spec x

private lemma reduction_forward_value (hφ : P.φ.Finite) (X : InfFrobTupleCat P)
    (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (n : ℕ) (x : carrier X) :
    let t := limitPair hφ X a b hab h
    value (level X n) a (reduction X n x) (reduction X n (t.forward (gen P.φ x))) := by
  exact (congrArg (value (level X n) a (reduction X n x))
    (normalized_reduction hφ X a b hab h n x)).mpr
    (finite_forward_value X a b hab h n (reduction X n x))

private lemma value_of_height {R : Type u} [CommRing R] {r : R} {φ : R →+* R}
    (N : WeakFrobMod φ r) (a b : ℤ) (hh : HasHeight φ r N a b) (x : N.M) :
    ∃ y : N.M, value N a x y :=
  hh.2.2.2.2 _ (Submodule.subset_span ⟨x, rfl⟩)

private lemma value_of_unit {R : Type u} [CommRing R] {r : R} {φ : R →+* R}
    (N : WeakFrobMod φ r) (hu : IsUnit r) (a : ℤ) (x : N.M) :
    ∃ y : N.M, value N a x y := by
  let := unit_invert_isIso r hu N.M
  let z := N.frob (gen (frobToLoc φ r) x)
  let c := dUnit r ^ a
  obtain ⟨y,hy⟩ := (ConcreteCategory.bijective_of_isIso (toInvert r N.M)).2 (c⁻¹ • z)
  refine ⟨y, ?_⟩
  change z = c • (toInvert r N.M y : (invert r).obj N.M)
  exact ((congrArg (fun w : (invert r).obj N.M => c • w) hy).trans (smul_inv_smul c z)).symm

private lemma residue_ext {R : Type u} [CommRing R] (t : ℕ) (V : ModuleCat.{u} R)
    [IsHausdorff (Ideal.span {(t : R)}) V] (S : ℕ → Type u) [∀ n, CommRing (S n)]
    (f : ∀ n, R →+* S n) (e : ∀ n, (R ⧸ Ideal.span {(t : R) ^ (n+1)}) ≃+* S n)
    (he : ∀ n r, e n (Ideal.Quotient.mk _ r) = f n r)
    (v w : V) (h : ∀ n, gen (f n) v = gen (f n) w) : v = w := by
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(t : R)})).2
  intro n
  cases n with
  | zero => simp only [pow_zero, one_smul, SModEq.sub_mem, Submodule.mem_top]
  | succ n =>
    rw [Ideal.span_singleton_pow]
    exact (quotientTensorEquiv _ (f n) (e n) (he n) V).injective
      ((quotientTensorEquiv_mk _ _ _ _ V v).trans ((h n).trans (quotientTensorEquiv_mk _ _ _ _ V w).symm))

section FiniteValues
variable {R : Type u} [CommRing R] {ι : Type u} {d : R}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    (D : FrobData d T) (h : Core d T) (Y : FrobTuple D)

private lemma chartEt_value (a : ℤ) {x y : (frobObject D h Y).M}
    (hx : value (frobObject D h Y) a x y) : value Y.obj.et a x.val y.val := by
  let ev := chartEtEval D h Y
  have hv := value_change (toLoc d) D.toLoc_comp rfl (frobObject D h Y) a hx
  have hm := value_map (frobEval D h Y).et a hv
  change value Y.obj.et a (ev (gen (toLoc d) x)) (ev (gen (toLoc d) y)) at hm
  exact (congrArg₂ (value Y.obj.et a) (chartEtEval_unit D h Y x) (chartEtEval_unit D h Y y)).mp hm

private lemma chartLoc_value (i : ι) (a : ℤ) {x y : (frobObject D h Y).M}
    (hx : value (frobObject D h Y) a x y) :
    value (Y.obj.loc i) a (chartLocValue D h Y i x) (chartLocValue D h Y i y) := by
  let ev := chartLocEval D h Y i
  let f := algebraMap R (T i)
  have hv := value_change f (D.algebraMap_comp i) rfl (frobObject D h Y) a hx
  have hm := value_map ((frobEval D h Y).loc i) a hv
  change value (Y.obj.loc i) a (ev (gen f x)) (ev (gen f y)) at hm
  exact (congrArg₂ (value (Y.obj.loc i) a) (chartLocEval_unit D h Y i x) (chartLocEval_unit D h Y i y)).mp hm

end FiniteValues

private lemma finite_et_value (X : InfFrobTupleCat P) (n : ℕ) (a : ℤ) {x y : (level X n).M}
    (h : value (level X n) a x y) :
    value (reducedEt X (n+1)) a (coord X n x) (coord X n y) :=
  chartEt_value (P.frobData (n+1)) (Bridge.core P (n+1)) (tupleLevel X (n+1)) a h

private lemma finite_loc_value (X : InfFrobTupleCat P) (n : ℕ) (q : P.Ass) (a : ℤ)
    {x y : (level X n).M} (h : value (level X n) a x y) :
    value (reducedLoc X (n+1) q) a (finiteLocCoord X q n x) (finiteLocCoord X q n y) :=
  chartLoc_value (P.frobData (n+1)) (Bridge.core P (n+1)) (tupleLevel X (n+1)) q a h

private lemma et_forward (hφ : P.φ.Finite) (X : InfFrobTupleCat P)
    (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (x : carrier X) :
    let y := (limitPair hφ X a b hab h).forward (gen P.φ x)
    value X.obj.et a (etValue X x) (etValue X y) := by
  let y := (limitPair hφ X a b hab h).forward (gen P.φ x)
  have hu : IsUnit P.dEt := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away P.d) P.d).map
    (algebraMap (Localization.Away P.d) P.AEt)
  obtain ⟨v,hv⟩ := value_of_unit X.obj.et hu a (etValue X x)
  suffices v = etValue X y by simpa only [this] using hv
  let := et_separated X
  apply residue_ext p X.obj.et.M (fun n => Localization.Away (P.dModP (n+1)))
    (fun n => P.reduceEt (n+1)) (fun n => P.quotAEtEquiv (n+1)) (fun _ _ => rfl)
  intro n
  let k := n+1
  have hn := value_change (P.reduceEt k) (P.reduceEt_comp_φEt k) (P.reduceEt_algebraMap k P.d) X.obj.et a hv
  have hm := finite_et_value X n a (reduction_forward_value hφ X a b hab h n x)
  change value (reducedEt X k) a (coord X n (reduction X n x)) (coord X n (reduction X n y)) at hm
  have hm' := (congrArg₂ (value (reducedEt X k) a)
    ((exists_reduction X n).choose_spec x) ((exists_reduction X n).choose_spec y)).mp hm
  let := unit_invert_isIso _ (IsLocalization.Away.algebraMap_isUnit (P.dModP k)) (reducedEt X k).M
  exact value_unique (reducedEt X k) (ConcreteCategory.bijective_of_isIso _).1 hn hm'

end PrimitivePurity.Proof.Infinite.ComparisonsLemmas

namespace PrimitivePurity.Proof.Infinite
open ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

lemma et_equivariant (hφ : P.φ.Finite) (X : InfFrobTupleCat P) :
    (frobPullbackInvert P.φEt P.dEt).map (etEval X) ≫ X.obj.et.frob =
      ((infEtBaseChange P).obj (object hφ X)).frob ≫ (invert P.dEt).map (etEval X) := by
  let a := (exists_height X).choose
  let H := (exists_height X).choose_spec
  let t := limitPair hφ X a H.choose H.choose_spec.1 H.choose_spec.2
  apply comm_of_values (algebraMap A P.AEt) P.algebraMap_comp_φEt rfl
    (unnormalize t a) X.obj.et _ a
  intro x
  let y := t.forward (gen P.φ x)
  refine ⟨y, limit_forward_value hφ X a H.choose H.choose_spec.1 H.choose_spec.2 x, ?_⟩
  have hv := et_forward hφ X a H.choose H.choose_spec.1 H.choose_spec.2 x
  exact (congrArg₂ (value X.obj.et a) (adjoint_unit _ (E := X.obj.et.M) (etValue X) x)
    (adjoint_unit _ (E := X.obj.et.M) (etValue X) y)).mpr hv

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

private lemma loc_forward (hφ : P.φ.Finite) (X : InfFrobTupleCat P)
    (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (q : P.Ass) (x : carrier X) :
    let y := (limitPair hφ X a b hab h).forward (gen P.φ x)
    value (X.obj.loc q) a (locValue X q x) (locValue X q y) := by
  let y := (limitPair hφ X a b hab h).forward (gen P.φ x)
  obtain ⟨v,hv⟩ := value_of_height _ a b (h.2 q) (locValue X q x)
  suffices v = locValue X q y by simpa only [this] using hv
  let := P.isNoetherianRing_ALoc q
  let _ : Module.Finite (P.ALoc q) (X.obj.loc q).M := (X.property.2 q).1
  let B := Localization.AtPrime (q : Ideal A)
  let J := (P.locIdeal q).map (algebraMap B (P.ALoc q))
  let _ : IsAdicComplete J (P.ALoc q) := AdicCompletion.isAdicComplete_self _
    (Submodule.fg_span (Set.Finite.insert _ (Set.finite_singleton _)))
  have hj : Ideal.span {(p : P.ALoc q)} ≤ Ring.jacobson (P.ALoc q) := by
    rw [Ideal.span_singleton_le_iff_mem]
    apply IsAdicComplete.le_jacobson J
    rw [← map_natCast (algebraMap B (P.ALoc q)) p]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))
  let := IsHausdorff.of_le_jacobson _ (X.obj.loc q).M hj
  apply residue_ext p (X.obj.loc q).M (fun n => P.ALocModP (n+1) q)
    (fun n => locQuot P q (n+1)) (fun _ => RingEquiv.refl _) (fun _ _ => rfl)
  intro n
  let k := n+1
  have hn := value_change (locQuot P q k) (ψ := P.φALocModP k q) (RingHom.ext fun _ => rfl)
    (s := algebraMap (P.ModP k) (P.ALocModP k q) (P.dModP k)) rfl (X.obj.loc q) a hv
  have hm := finite_loc_value X n q a (reduction_forward_value hφ X a b hab h n x)
  have hm' := (congrArg₂ (value (reducedLoc X k q) a)
    (loc_reduction_value X q n x) (loc_reduction_value X q n y)).mp hm
  exact value_unique (reducedLoc X k q)
    (chartLoc_unit_inj (P.frobData k) (Bridge.core P k) (tupleLevel X k) q) hn hm'

end PrimitivePurity.Proof.Infinite.ComparisonsLemmas

namespace PrimitivePurity.Proof.Infinite
open ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

lemma loc_equivariant (hφ : P.φ.Finite) (X : InfFrobTupleCat P) (q : P.Ass) :
    (frobPullbackInvert (P.φALoc q) _).map (locEval X q) ≫ (X.obj.loc q).frob =
      ((infLocBaseChange P q).obj (object hφ X)).frob ≫ (invert _).map (locEval X q) := by
  let a := (exists_height X).choose
  let H := (exists_height X).choose_spec
  let t := limitPair hφ X a H.choose H.choose_spec.1 H.choose_spec.2
  apply comm_of_values (algebraMap A (P.ALoc q)) (RingHom.ext (fun x => (P.φALoc_algebraMap q x).symm)) rfl
    (unnormalize t a) (X.obj.loc q) _ a
  intro x
  let y := t.forward (gen P.φ x)
  refine ⟨y, limit_forward_value hφ X a H.choose H.choose_spec.1 H.choose_spec.2 x, ?_⟩
  have hv := loc_forward hφ X a H.choose H.choose_spec.1 H.choose_spec.2 q x
  exact (congrArg₂ (value (X.obj.loc q) a) (adjoint_unit _ (E := (X.obj.loc q).M) (locValue X q) x)
    (adjoint_unit _ (E := (X.obj.loc q).M) (locValue X q) y)).mpr hv

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma et_unit (X : InfFrobTupleCat P) :
    unitMap (algebraMap A P.AEt) _ ≫ (res (algebraMap A P.AEt)).map (etEval X) = etValue X :=
  ((ModuleCat.extendRestrictScalarsAdj _).homEquiv _ _).apply_symm_apply (etValue X)

lemma loc_unit (X : InfFrobTupleCat P) (q : P.Ass) :
    unitMap (algebraMap A (P.ALoc q)) _ ≫ (res (algebraMap A (P.ALoc q))).map (locEval X q) = locValue X q :=
  ((ModuleCat.extendRestrictScalarsAdj _).homEquiv _ _).apply_symm_apply (locValue X q)

lemma et_natural {X Y : InfFrobTupleCat P} (f : X ⟶ Y) :
    (extSc (algebraMap A P.AEt)).map (map f) ≫ etEval Y = etEval X ≫ f.hom.et.hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact (ConcreteCategory.congr_hom (et_unit Y) (map f x)).trans
    (congrArg f.hom.et.hom (ConcreteCategory.congr_hom (et_unit X) x).symm)

lemma loc_natural {X Y : InfFrobTupleCat P} (f : X ⟶ Y) (q : P.Ass) :
    (extSc (algebraMap A (P.ALoc q))).map (map f) ≫ locEval Y q = locEval X q ≫ (f.hom.loc q).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact (ConcreteCategory.congr_hom (loc_unit Y q) (map f x)).trans
    (congrArg (f.hom.loc q).hom (ConcreteCategory.congr_hom (loc_unit X q) x).symm)

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

private lemma projection_square {R B C D : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing D]
    (f : R →+* B) (g : B →+* D) (j : R →+* C) (k : C →+* D) (sq : g.comp f = k.comp j)
    (V : ModuleCat.{u} R) {E : ModuleCat.{u} B} {L : ModuleCat.{u} C}
    (a : (extSc f).obj V ⟶ E) (b : (extSc j).obj V ⟶ L)
    (c : (extSc g).obj E ⟶ (extSc k).obj L)
    (hc : ∀ x : V, c (gen g (a (gen f x))) = gen k (b (gen j x))) :
    (extSc g).map a ≫ c = (scalarSquare f g j k sq).hom.app V ≫ (extSc k).map b := by
  apply double_ext f g
  intro x
  change c (gen g (a (gen f x))) = (extSc k).map b ((scalarSquare _ _ _ _ sq).hom.app V _)
  rw [scalarSquare_unit]
  exact hc x

/-- The overlap square for the two adjoint evaluation maps is detected on their common generators. -/
private lemma adjoint_projection_square {R B C D : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing D]
    (f : R →+* B) (g : B →+* D) (j : R →+* C) (k : C →+* D) (sq : g.comp f = k.comp j)
    {V : ModuleCat.{u} R} {E : ModuleCat.{u} B} {L : ModuleCat.{u} C}
    (a : V ⟶ (res f).obj E) (b : V ⟶ (res j).obj L) (c : (extSc g).obj E ⟶ (extSc k).obj L)
    (hc : ∀ x : V, c (gen g (a x)) = gen k (b x)) :
    (extSc g).map (((ModuleCat.extendRestrictScalarsAdj f).homEquiv V E).symm a) ≫ c =
      (scalarSquare f g j k sq).hom.app V ≫
        (extSc k).map (((ModuleCat.extendRestrictScalarsAdj j).homEquiv V L).symm b) := by
  apply projection_square f g j k sq V
  intro x
  rw [adjoint_unit, adjoint_unit]
  exact hc x

private lemma projection_glue_value (X : InfFrobTupleCat P) (q : P.Ass) (x : carrier X) :
    (X.obj.glue q).hom.hom (gen (P.etToLocEt q) (V := X.obj.et.M) (etValue X x)) =
      gen (P.locToLocEt q) (V := (X.obj.loc q).M) (locValue X q x) := x.property q

private lemma overlap_square_eq (q : P.Ass) :
    infBaseChangeGlue P q = scalarSquare (algebraMap A P.AEt) (P.etToLocEt q)
      (algebraMap A (P.ALoc q)) (P.locToLocEt q) (P.etToLocEt_comp_algebraMap q) := rfl

private lemma glue_square_from_values (q : P.Ass)
    (E : WeakFrobMod P.φEt P.dEt) (L : WeakFrobMod (P.φALoc q) (algebraMap A (P.ALoc q) P.d))
    (V : ModuleCat.{u} A) (e : V ⟶ (res (algebraMap A P.AEt)).obj E.M)
    (l : V ⟶ (res (algebraMap A (P.ALoc q))).obj L.M)
    (c : (P.etOverlap q).obj E ⟶ (P.locOverlap q).obj L)
    (he : ∀ x : V, c.hom (gen (P.etToLocEt q) (V := E.M) (e x)) =
      gen (P.locToLocEt q) (V := L.M) (l x)) :
    (extSc (P.etToLocEt q)).map (((ModuleCat.extendRestrictScalarsAdj _).homEquiv V E.M).symm e) ≫
      c.hom = (infBaseChangeGlue P q).hom.app V ≫
        (extSc (P.locToLocEt q)).map (((ModuleCat.extendRestrictScalarsAdj _).homEquiv V L.M).symm l) := by
  rw [overlap_square_eq]
  exact adjoint_projection_square _ _ _ _ (P.etToLocEt_comp_algebraMap q)
    (V := V) (E := E.M) (L := L.M) e l c.hom he

end PrimitivePurity.Proof.Infinite.ComparisonsLemmas

namespace PrimitivePurity.Proof.Infinite
open ComparisonsLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
set_option maxRecDepth 4096

lemma glue_square (X : InfFrobTupleCat P) (q : P.Ass) :
    (extSc (P.etToLocEt q)).map (etEval X) ≫ (X.obj.glue q).hom.hom =
      (infBaseChangeGlue P q).hom.app (carrier X) ≫ (extSc (P.locToLocEt q)).map (locEval X q) := by
  exact glue_square_from_values q X.obj.et (X.obj.loc q) (carrier X)
    (etValue X) (locValue X q) (X.obj.glue q).hom (projection_glue_value X q)

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-! The finite-Frobenius replacement for Ogus.tex 2228–2232,
following the minimum-lattice argument of DLMS, Lemma 4.25. -/
lemma finite_frob_mod (P : OrientedTransversalRegularPrism p A) (hφ : P.φ.Finite) (k : ℕ) :
    (P.φModP k).Finite := by
  apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk _)
  exact (RingHom.Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective).comp hφ

/-- The right scalar module of an endomorphism. -/
abbrev scalarModule {R : Type u} [CommRing R] (φ : R →+* R) :=
  (res φ).obj (ModuleCat.of R R)

lemma projective_frob_mod (P : OrientedTransversalRegularPrism p A) (hφ : P.φ.Finite) (k : ℕ) :
    Module.Projective (P.ModP k) (scalarModule (P.φModP k)) := by
  let := Bridge.noetherian_modP P k
  let _ : Module.Finite (P.ModP k) (scalarModule (P.φModP k)) := finite_frob_mod P hφ k
  let _ : Module.Flat (P.ModP k) (scalarModule (P.φModP k)) := P.φModP_flat k
  let _ := Module.finitePresentation_of_finite (P.ModP k) (scalarModule (P.φModP k))
  exact Module.Flat.projective_of_finitePresentation

abbrev space (X : InfFrobTupleCat P) (n : ℕ) := Submodule (P.ModP (n+1)) (level X n).M

/-- Full lattices of height [a,b] in the fixed finite intersection. -/
def fullHeight (X : InfFrobTupleCat P) (n : ℕ) (a b : ℤ) (S : space X n) : Prop :=
  ∃ (N : WeakFrobMod (P.φModP (n+1)) (P.dModP (n+1))) (i : N ⟶ level X n),
    HasHeight _ _ N a b ∧ Function.Injective i.hom.hom ∧
      IsIso ((invert (P.dModP (n+1))).map i.hom) ∧ LinearMap.range i.hom.hom = S

def minimum (X : InfFrobTupleCat P) (n : ℕ) (a b : ℤ) : space X n :=
  sInf {S | fullHeight X n a b S}

lemma power_in_minimum (X : InfFrobTupleCat P) (a b : ℤ) (hab : a ≤ b) (h : X.HasHeight a b) (n : ℕ) :
    ∃ r : ℕ, ∀ y : (level X n).M, P.dModP (n+1) ^ r • y ∈ minimum X n a b := by
  obtain ⟨r, hr⟩ := coker_torsion_of_height P (n+1) a b hab
  refine ⟨r, fun y => Submodule.mem_sInf.mpr ?_⟩
  rintro S ⟨N, i, hN, hi, hloc, rfl⟩
  exact hr N _ i hN (level_height X a b hab h n) hi hloc y

/-- Image of a submodule in the intrinsic Frobenius pullback. -/
def pulled {R : Type u} [CommRing R] (φ : R →+* R) {V : ModuleCat.{u} R} (S : Submodule R V) :
    Submodule R ((extSc φ).obj V) :=
  LinearMap.range ((extSc φ).map (ModuleCat.ofHom (X := ModuleCat.of R S) (Y := V) S.subtype)).hom

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.MinimalLemmas.MinimalLattice
open scoped TensorProduct

/-! Module calculations for full height-bounded lattices in the repair of
Ogus.tex 2228–2232. -/
def contract {R L : Type u} [CommRing R] [AddCommGroup L] [Module R L]
    (f : L →ₗ[R] R) (V : Type u) [AddCommGroup V] [Module R V] :
    L ⊗[R] V →ₗ[R] V := (TensorProduct.lid R V).toLinearMap.comp (f.rTensor V)

/-- The components of a tensor in a finite projective dual frame detect its submodule. -/
lemma tensor_member {R L V : Type u} [CommRing R] [AddCommGroup L] [Module R L]
    [Module.Finite R L] [Module.Projective R L] [AddCommGroup V] [Module R V]
    (S : Submodule R V) (z : L ⊗[R] V) :
    z ∈ LinearMap.range (S.subtype.lTensor L) ↔ ∀ f : L →ₗ[R] R, contract f V z ∈ S := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ f
    induction w using TensorProduct.inductionOn with
    | tmul l x => exact S.smul_mem (f l) x.property
    | add x y hx hy => simpa only [map_add] using S.add_mem hx hy
  · intro hz
    obtain ⟨n, q, j, _, _, hq⟩ := Module.Finite.exists_comp_eq_id_of_projective R L
    let c (i : Fin n) := (LinearMap.proj i).comp j
    let e (i : Fin n) := q (Pi.single i 1)
    have hsum (l : L) : ∑ i, c i l • e i = l := by
      calc
        _ = q (∑ i, c i l • Pi.single i (1 : R)) := by simp only [map_sum, map_smul, e]
        _ = q (j l) := by
          congr 1
          ext k
          simp [Pi.single_apply, c, Finset.sum_apply, Pi.smul_apply]
        _ = l := LinearMap.congr_fun hq l
    refine ⟨∑ i, e i ⊗ₜ[R] (⟨contract (c i) V z, hz (c i)⟩ : S), ?_⟩
    rw [map_sum]
    change ∑ i, e i ⊗ₜ[R] contract (c i) V z = z
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul l x =>
      change ∑ i, e i ⊗ₜ[R] (c i l • x) = l ⊗ₜ[R] x
      simp_rw [← TensorProduct.smul_tmul]
      rw [← TensorProduct.sum_tmul, hsum]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

section Lattice
open Difference
variable {R : Type u} [CommRing R] {φ : R →+* R} {d : R}

abbrev twist (X : WeakFrobMod φ d) := (ModuleCat.extendScalars φ).obj X.M

/-- The integral Frobenius pullback maps to the localized lattice. -/
def action (X : WeakFrobMod φ d) :
    twist X ⟶ (ModuleCat.restrictScalars (toLoc d)).obj ((invert d).obj X.M) :=
  toInvert d (twist X) ≫ (ModuleCat.restrictScalars (toLoc d)).map
    ((ModuleCat.extendScalarsComp φ (toLoc d)).inv.app X.M ≫ X.frob)

private lemma action_unit (X : WeakFrobMod φ d) (x : X.M) :
    action X (unitTensor φ x) = X.frob (unitTensor (frobToLoc φ d) x) := by
  let e := (ModuleCat.extendScalarsComp φ (toLoc d)).app X.M
  have h := ModuleCat.extendScalarsComp_hom_app_one_tmul φ (toLoc d) X.M x
  exact congrArg X.frob ((congrArg e.inv h.symm).trans
    (ConcreteCategory.congr_hom e.hom_inv_id _))

private lemma span_units {S : Type u} [CommRing S] (g : R →+* S) (M : ModuleCat.{u} R) :
    Submodule.span S (Set.range (unitTensor g (M := M))) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    change S at s
    have h := ModuleCat.ExtendScalars.smul_tmul g s (1 : S) x
    rw [mul_one] at h
    exact h ▸ Submodule.smul_mem _ (s : S) (Submodule.subset_span ⟨x, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

private lemma action_range (X : WeakFrobMod φ d) :
    LinearMap.range (action X).hom = frobImage φ d X := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← span_units φ X.M]
    apply Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr _)
    rintro _ ⟨x, rfl⟩
    change action X (unitTensor φ x) ∈ frobImage φ d X
    rw [action_unit]
    exact Submodule.subset_span ⟨x, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨unitTensor φ x, action_unit X x⟩

private lemma action_comm {X Y : WeakFrobMod φ d} (f : X ⟶ Y) (v : twist X) :
    action Y ((ModuleCat.extendScalars φ).map f.hom v) = (invert d).map f.hom (action X v) := by
  have h : (ModuleCat.extendScalars φ).map f.hom ≫ action Y =
      action X ≫ (ModuleCat.restrictScalars (toLoc d)).map ((invert d).map f.hom) := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change action Y (unitTensor φ (f.hom x)) = (invert d).map f.hom (action X (unitTensor φ x))
    rw [action_unit, action_unit]
    exact ConcreteCategory.congr_hom f.comm (unitTensor (frobToLoc φ d) x)
  exact ConcreteCategory.congr_hom h v

abbrev coeff (d : R) (i : ℤ) : Localization.Away d :=
  ((dUnit d ^ i : (Localization.Away d)ˣ) : Localization.Away d)

abbrev incl {V : ModuleCat.{u} R} (S : Submodule R V) :
    ModuleCat.of R S ⟶ V := ModuleCat.ofHom S.subtype

private lemma pull_range {N V : ModuleCat.{u} R} (φ : R →+* R) (i : N ⟶ V)
    (hi : Function.Injective i.hom) :
    pulled φ (LinearMap.range i.hom) = LinearMap.range ((extSc φ).map i).hom := by
  let e := LinearEquiv.ofInjective i.hom hi
  let t : N ⟶ ModuleCat.of R (LinearMap.range i.hom) := ModuleCat.ofHom e.toLinearMap
  have ht : IsIso t := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have ht' := (ConcreteCategory.bijective_of_isIso ((extSc φ).map t)).2
  have he : i = t ≫ incl (LinearMap.range i.hom) := rfl
  conv_rhs => rw [he, Functor.map_comp]
  change _ = LinearMap.range (((extSc φ).map (incl _)).hom.comp (((extSc φ).map t).hom))
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr ht', Submodule.map_top]
  rfl

lemma full_bounds {M N : WeakFrobMod φ d} (i : N ⟶ M)
    (hi : Function.Injective i.hom) {a b : ℤ} (hN : HasHeight φ d N a b) :
    (∀ x ∈ LinearMap.range i.hom.hom, ∃ v ∈ pulled φ (LinearMap.range i.hom.hom),
      action M v = coeff d b • (toInvert d M.M x : (invert d).obj M.M)) ∧
    (∀ v ∈ pulled φ (LinearMap.range i.hom.hom), ∃ x ∈ LinearMap.range i.hom.hom,
      action M v = coeff d a • (toInvert d M.M x : (invert d).obj M.M)) := by
  rw [pull_range _ _ hi]
  constructor
  · rintro _ ⟨x, rfl⟩
    have hb := hN.2.2.2.1 x
    rw [← action_range] at hb
    obtain ⟨v, hv⟩ := hb
    refine ⟨_, ⟨v, rfl⟩, ?_⟩
    rw [action_comm, hv]
    exact ((invert d).map i.hom).hom.map_smul (coeff d b) _
  · rintro _ ⟨v, rfl⟩
    have hv : action N v ∈ frobImage _ _ N := action_range N ▸ ⟨v, rfl⟩
    obtain ⟨x, hx⟩ := hN.2.2.2.2 _ hv
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    rw [action_comm, hx]
    exact ((invert d).map i.hom).hom.map_smul (coeff d a) _

lemma scaled_incl_isIso {V : ModuleCat.{u} R} (S : Submodule R V) (c : R)
    (hc : ∀ x : V, c • x ∈ S) {B : Type u} [CommRing B] (g : R →+* B)
    (hu : IsUnit (g c)) : IsIso ((extSc g).map (incl S)) := by
  let j : V ⟶ ModuleCat.of R S := ModuleCat.ofHom ((c • LinearMap.id).codRestrict S hc)
  let u := hu.unit
  let f := (extSc g).map (incl S)
  let k := (extSc g).map j
  refine ⟨⟨(↑u⁻¹ : B) • k, ?_, ?_⟩⟩
  · apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (↑u⁻¹ : B) • unitTensor g (M := ModuleCat.of R S) (c • x) = unitTensor g x
    have hs := (unitMap g (ModuleCat.of R S)).hom.map_smul c x
    change unitTensor g (c • x) = g c • unitTensor g x at hs
    rw [hs, smul_smul, ← hu.unit_spec, Units.inv_mul, one_smul]
  · apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change f ((↑u⁻¹ : B) • unitTensor g (j x)) = unitTensor g x
    rw [map_smul]
    change (↑u⁻¹ : B) • unitTensor g (M := V) (c • x) = unitTensor g x
    have hs := (unitMap g V).hom.map_smul c x
    change unitTensor g (c • x) = g c • unitTensor g x at hs
    rw [hs, smul_smul, ← hu.unit_spec, Units.inv_mul, one_smul]

lemma height_submodule {M : WeakFrobMod φ d} {a b : ℤ}
    (hab : a ≤ b) (hF : IsIso M.frob) (hd : IsSMulRegular M.M d)
    (S : Submodule R M.M) (hfin : Module.Finite R S)
    (hI : IsIso ((invert d).map (incl S))) (hP : IsIso ((frobPullbackInvert φ d).map (incl S)))
    (lo : ∀ x ∈ S, ∃ v ∈ pulled φ S,
      action M v = coeff d b • (toInvert d M.M x : (invert d).obj M.M))
    (hi : ∀ v ∈ pulled φ S, ∃ x ∈ S,
      action M v = coeff d a • (toInvert d M.M x : (invert d).obj M.M)) :
    ∃ (N : WeakFrobMod φ d) (i : N ⟶ M), HasHeight φ d N a b ∧ Function.Injective i.hom.hom ∧
      IsIso ((invert d).map i.hom) ∧ LinearMap.range i.hom.hom = S := by
  let N : WeakFrobMod φ d := ⟨ModuleCat.of R S,
    (frobPullbackInvert φ d).map (incl S) ≫ M.frob ≫ inv ((invert d).map (incl S))⟩
  let i : N ⟶ M := ⟨incl S, by
    change _ = (_ ≫ _ ≫ inv _) ≫ _
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  have hinj := (ConcreteCategory.bijective_of_isIso ((invert d).map (incl S))).1
  refine ⟨N, i, ⟨hab, ⟨hfin, ?_⟩, ?_, ?_, ?_⟩, Subtype.val_injective, hI, S.range_subtype⟩
  · dsimp only [N]
    infer_instance
  · intro x y he
    exact Subtype.ext (hd (congrArg Subtype.val he))
  · intro x
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := lo x.val x.property
    rw [← action_range]
    refine ⟨v, hinj ?_⟩
    exact (action_comm i v).symm.trans (hv.trans (((invert d).map (incl S)).hom.map_smul (coeff d b) (toInvert d N.M x)).symm)
  · rintro z hz
    rw [← action_range] at hz
    obtain ⟨v, rfl⟩ := hz
    obtain ⟨x, hx, he⟩ := hi _ ⟨v, rfl⟩
    refine ⟨⟨x, hx⟩, hinj ?_⟩
    exact (action_comm i v).symm.trans
      (he.trans (((invert d).map (incl S)).hom.map_smul (coeff d a) (toInvert d N.M ⟨x, hx⟩)).symm)

end Lattice

lemma intersect_height {R : Type u} [CommRing R] [IsNoetherianRing R]
    {φ : R →+* R} {d : R} {M : WeakFrobMod φ d} {a b : ℤ} (hM : HasHeight φ d M a b)
    (hφu : IsUnit (frobToLoc φ d d)) (htw : IsSMulRegular (twist M) d)
    (C : Set (Submodule R M.M))
    (lattice : ∀ S ∈ C, ∃ (N : WeakFrobMod φ d) (i : N ⟶ M), HasHeight φ d N a b ∧
      Function.Injective i.hom.hom ∧ IsIso ((invert d).map i.hom) ∧ LinearMap.range i.hom.hom = S)
    (hb : ∃ r : ℕ, ∀ y : M.M, d ^ r • y ∈ sInf C)
    (hpull : pulled φ (sInf C) = ⨅ t : C, pulled φ t.val) :
    ∃ (N : WeakFrobMod φ d) (i : N ⟶ M), HasHeight φ d N a b ∧ Function.Injective i.hom.hom ∧
      IsIso ((invert d).map i.hom) ∧ LinearMap.range i.hom.hom = sInf C := by
  let K := sInf C
  have allBounds (S : Submodule R M.M) (hS : S ∈ C) :
      (∀ x ∈ S, ∃ v ∈ pulled φ S, action M v = coeff d b • (toInvert d M.M x : (invert d).obj M.M)) ∧
      (∀ v ∈ pulled φ S, ∃ x ∈ S, action M v = coeff d a • (toInvert d M.M x : (invert d).obj M.M)) := by
    obtain ⟨N, i, hN, hi, _, rfl⟩ := lattice S hS
    exact full_bounds i hi hN
  obtain ⟨r, hr⟩ := hb
  have hu : IsUnit (toLoc d d) := IsLocalization.Away.algebraMap_isUnit d
  let : IsIso M.frob := hM.2.1.2
  have hA : Function.Injective (action M) :=
    (ConcreteCategory.bijective_of_isIso M.frob).1.comp
      ((ConcreteCategory.bijective_of_isIso ((ModuleCat.extendScalarsComp φ (toLoc d)).inv.app M.M)).1.comp
        (Difference.injective_toInvert _ htw))
  let : Module.Finite R M.M := hM.2.1.1
  refine height_submodule hM.1 hM.2.1.2 hM.2.2.1 K inferInstance
    (scaled_incl_isIso K _ hr _ (by rw [map_pow]; exact hu.pow r))
    (scaled_incl_isIso K _ hr _ (by rw [map_pow]; exact hφu.pow r)) ?_ ?_
  · intro x hx
    have hl := hM.2.2.2.1 x
    rw [← action_range] at hl
    obtain ⟨v, hv⟩ := hl
    refine ⟨v, ?_, hv⟩
    change v ∈ pulled φ (sInf C)
    rw [hpull, Submodule.mem_iInf]
    intro S
    obtain ⟨u, hu', heq⟩ := (allBounds S S.property).1 x ((show K ≤ S.val from sInf_le S.property) hx)
    exact hA (heq.trans hv.symm) ▸ hu'
  · intro v hv
    have ha : action M v ∈ frobImage _ _ M := action_range M ▸ ⟨v, rfl⟩
    obtain ⟨x, hx⟩ := hM.2.2.2.2 _ ha
    refine ⟨x, Submodule.mem_sInf.mpr ?_, hx⟩
    intro S hS
    have hvall : v ∈ ⨅ t : C, pulled φ t.val := hpull ▸ hv
    rw [Submodule.mem_iInf] at hvall
    have hv' := hvall ⟨S, hS⟩
    obtain ⟨y, hy, heq⟩ := (allBounds S hS).2 v hv'
    have hyx : y = x := Difference.injective_toInvert _ hM.2.2.1
      ((dUnit d ^ a).isUnit.smul_left_cancel.mp (heq.symm.trans hx))
    exact hyx ▸ hy

open scoped ChangeOfRings TensorProduct in
/-- Clearing denominators in `N[1/r] = R[1/r] ⊗_R N`: every element times some `r ^ k` is
`1 ⊗ n`. -/
lemma exists_pow_smul_eq {R : Type u} [CommRing R] (r : R) (N : ModuleCat.{u} R)
    (z : (invert r).obj N) :
    ∃ k : ℕ, ∃ n : N, (toLoc r (r ^ k)) • z = toInvert r N n := by
  have hadd : ∀ z w : (invert r).obj N,
      (∃ k : ℕ, ∃ n : N, (toLoc r (r ^ k)) • z = toInvert r N n) →
      (∃ k : ℕ, ∃ n : N, (toLoc r (r ^ k)) • w = toInvert r N n) →
      ∃ k : ℕ, ∃ n : N, (toLoc r (r ^ k)) • (z + w) = toInvert r N n := by
    rintro z w ⟨k₁, n₁, h₁⟩ ⟨k₂, n₂, h₂⟩
    refine ⟨k₁ + k₂, r ^ k₂ • n₁ + r ^ k₁ • n₂, ?_⟩
    have e₁ : toLoc r (r ^ (k₁ + k₂)) • z = toLoc r (r ^ k₂) • (toLoc r (r ^ k₁) • z) := by
      rw [smul_smul, ← map_mul, ← pow_add, add_comm]
    have e₂ : toLoc r (r ^ (k₁ + k₂)) • w = toLoc r (r ^ k₁) • (toLoc r (r ^ k₂) • w) := by
      rw [smul_smul, ← map_mul, ← pow_add]
    rw [smul_add, e₁, e₂, h₁, h₂, map_add, map_smul, map_smul]
    rfl
  induction z using TensorProduct.inductionOn with
  | tmul s n =>
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hb⟩ :=
      IsLocalization.surj (Submonoid.powers r) (show Localization.Away r from s)
    refine ⟨k, b • n, ?_⟩
    rw [map_smul]
    show (toLoc r (r ^ k) * (show Localization.Away r from s)) ⊗ₜ[R, toLoc r] n =
      (toLoc r b * 1) ⊗ₜ[R, toLoc r] n
    rw [mul_one, mul_comm]
    exact congrArg (fun t : Localization.Away r => t ⊗ₜ[R, toLoc r] n) hb
  | add z w hz hw => exact hadd z w hz hw

section Bounds
open Difference
variable {R : Type u} [CommRing R] {φ : R →+* R} {d : R} {M : WeakFrobMod φ d}

abbrev locRes (d : R) (V : ModuleCat.{u} R) := (res (toLoc d)).obj ((invert d).obj V)

def weighted (d : R) (V : ModuleCat.{u} R) (j : ℤ) : V ⟶ locRes d V :=
  toInvert d V ≫ (res (toLoc d)).map (coeff d j • 𝟙 _)

private lemma weighted_apply (d : R) (V : ModuleCat.{u} R) (j : ℤ) (x : V) :
    weighted d V j x = coeff d j • (toInvert d V x : (invert d).obj V) := rfl

private lemma weighted_inj (d : R) (V : ModuleCat.{u} R) (j : ℤ) (hd : IsSMulRegular V d) :
    Function.Injective (weighted d V j).hom := fun _ _ h =>
  injective_toInvert V hd ((dUnit d ^ j).isUnit.smul_left_cancel.mp h)

private lemma weighted_pow (d : R) (V : ModuleCat.{u} R) {j l : ℤ} (h : l ≤ j) (x : V) :
    weighted d V l (d ^ (j-l).toNat • x) = weighted d V j x := by
  rw [weighted_apply, weighted_apply, map_smul]
  change coeff d l • (toLoc d (d ^ (j-l).toNat) • (toInvert d V x : (invert d).obj V)) = _
  have hp (k : ℕ) : toLoc d (d ^ k) = coeff d k := by
    rw [map_pow]
    simp only [coeff, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  rw [hp, smul_smul]
  have hj : l + ((j-l).toNat : ℤ) = j := by omega
  have eqc : coeff d l * coeff d ((j-l).toNat : ℕ) = coeff d j := by
    conv_rhs => rw [← hj]
    simp only [coeff, zpow_add, Units.val_mul]
  rw [eqc]

def familySpan {V W : Type u} [AddCommGroup W] [Module R W]
    (S : Set V) (f : V → W) := Submodule.span R (f '' S)

private lemma map_family {V W W' : Type u} [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module R W'] (S : Set V) (f : V → W) (g : W →ₗ[R] W') :
    (familySpan (R := R) S f).map g = familySpan S (fun x => g (f x)) := by
  rw [familySpan, Submodule.map_span, Set.image_image]
  rfl

private lemma span_weight (S : Submodule R M.M) (j : ℤ) :
    familySpan (S : Set M.M) (weighted d M.M j) = S.map (weighted d M.M j).hom := by
  calc
    _ = (Submodule.span R (S : Set M.M)).map (weighted d M.M j).hom :=
      (Submodule.map_span _ _).symm
    _ = _ := by rw [Submodule.span_eq]

private lemma span_action (S : Submodule R M.M) :
    familySpan (R := R) (W := ↥(locRes d M.M)) (S : Set M.M) (fun x => (M.frob (unitTensor (frobToLoc φ d) x) : locRes d M.M)) =
      (pulled φ S).map (action M).hom := by
  let g := (extSc φ).map (incl S)
  change _ = (LinearMap.range g.hom).map _
  rw [LinearMap.range_eq_map, ← span_units φ (ModuleCat.of R S), Submodule.map_span,
    Submodule.map_span, Set.image_image, ← Set.range_comp]
  apply congrArg (Submodule.span R)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, action_unit M x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, (action_unit M x.val).symm⟩

/-- Clear the three fractional powers against the common exponent `l`. The remaining
containments lie in the integral module, where the adjacent transition acts. -/
lemma normalized_bounds (S : Submodule R M.M) (a b c l : ℤ)
    (hla : l ≤ a) (hlb : l ≤ b) (hlc : l ≤ c) (hd : IsSMulRegular M.M d)
    (F : M.M → M.M) (hF : ∀ x, M.frob (unitTensor (frobToLoc φ d) x) = weighted d M.M c (F x)) :
    ((∀ x ∈ S, ∃ v ∈ pulled φ S, action M v = weighted d M.M b x) ∧
      (∀ v ∈ pulled φ S, ∃ x ∈ S, action M v = weighted d M.M a x)) ↔
    (familySpan (R := R) (S : Set M.M) (fun x => d ^ (b-l).toNat • x) ≤
        familySpan (S : Set M.M) (fun x => d ^ (c-l).toNat • F x) ∧
     familySpan (R := R) (S : Set M.M) (fun x => d ^ (c-l).toNat • F x) ≤
        familySpan (S : Set M.M) (fun x => d ^ (a-l).toNat • x)) := by
  let j := (weighted d M.M l).hom
  have hj := weighted_inj d M.M l hd
  have w (k : ℤ) (hk : l ≤ k) :
      (familySpan (R := R) (S : Set M.M) (fun x => d ^ (k-l).toNat • x)).map j =
        S.map (weighted d M.M k).hom := by
    rw [map_family, ← span_weight]
    exact congrArg (familySpan (R := R) (S : Set M.M)) (funext (weighted_pow d M.M hk))
  have wF :
      (familySpan (R := R) (S : Set M.M) (fun x => d ^ (c-l).toNat • F x)).map j =
        (pulled φ S).map (action M).hom := by
    rw [map_family, ← span_action]
    exact congrArg (familySpan (R := R) (S : Set M.M))
      (funext fun x => (weighted_pow d M.M hlc (F x)).trans (hF x).symm)
  have reflect (U W : Submodule R M.M) := (Submodule.map_le_map_iff_of_injective (f := j) hj U W).symm
  rw [reflect (familySpan _ (fun x : M.M => d ^ (b-l).toNat • x)) _,
    reflect (familySpan _ (fun x : M.M => d ^ (c-l).toNat • F x)) _, w b hlb, wF, w a hla]
  constructor
  · rintro ⟨lo, hi⟩
    refine ⟨fun _ ⟨x, hx, he⟩ => he ▸ lo x hx, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx, he⟩ := hi v hv
    exact ⟨x, hx, he.symm⟩
  · rintro ⟨lo, hi⟩
    refine ⟨fun x hx => lo ⟨x, hx, rfl⟩, ?_⟩
    intro v hv
    obtain ⟨x, hx, he⟩ := hi (show action M v ∈ (pulled φ S).map (action M).hom from ⟨v, hv, rfl⟩)
    exact ⟨x, hx, he.symm⟩

end Bounds

def semilinearFactor {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    (π₁ : R →+* B) (π₂ : R →+* C) (ρ : B →+* C) (hρ : ∀ z, ρ (π₁ z) = π₂ z)
    (hπ : Function.Surjective π₁) (V : ModuleCat.{u} B) (W : ModuleCat.{u} C)
    (t : (res π₁).obj V ⟶ (res π₂).obj W) : V →ₛₗ[ρ] W where
  toFun := t
  map_add' := t.hom.map_add
  map_smul' r x := by
    obtain ⟨z, rfl⟩ := hπ r
    rw [hρ]
    exact t.hom.map_smul z x

private lemma span_transfer {R R' V W : Type u} [CommRing R] [CommRing R'] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R' W] {ρ : R →+* R'} [RingHomSurjective ρ]
    (t : V →ₛₗ[ρ] W) (S : Submodule R V) (f : V → V) (g : W → W)
    (h : ∀ x, t (f x) = g (t x)) :
    (familySpan (R := R) (S : Set V) f).map t = familySpan (R := R') (S.map t : Set W) g := by
  rw [familySpan, familySpan, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg (Submodule.span R') (Set.image_congr (fun x _ => h x))

lemma transfer_bounds {R R' V W : Type u} [CommRing R] [CommRing R'] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R' W] {ρ : R →+* R'} [RingHomSurjective ρ]
    (t : V →ₛₗ[ρ] W) (S : Submodule R V) (d : R) (e : R') (he : ρ d = e)
    (F : V → V) (G : W → W) (hf : ∀ x, t (F x) = G (t x)) (i j k : ℕ)
    (h : familySpan (R := R) (S : Set V) (fun x => d ^ j • x) ≤
        familySpan (S : Set V) (fun x => d ^ k • F x) ∧
      familySpan (R := R) (S : Set V) (fun x => d ^ k • F x) ≤
        familySpan (S : Set V) (fun x => d ^ i • x)) :
    familySpan (R := R') (S.map t : Set W) (fun x => e ^ j • x) ≤
        familySpan (S.map t : Set W) (fun x => e ^ k • G x) ∧
      familySpan (R := R') (S.map t : Set W) (fun x => e ^ k • G x) ≤
        familySpan (S.map t : Set W) (fun x => e ^ i • x) := by
  have pw (m : ℕ) (x : V) : t (d ^ m • x) = e ^ m • t x := by rw [t.map_smulₛₗ, map_pow, he]
  have h1 (m : ℕ) := span_transfer t S (fun x => d ^ m • x) (fun x => e ^ m • x) (pw m)
  have h2 := span_transfer t S (fun x => d ^ k • F x) (fun x => e ^ k • G x)
    (fun x => (pw k (F x)).trans (congrArg (e ^ k • ·) (hf x)))
  rw [← h1 j, ← h1 i, ← h2]
  exact ⟨Submodule.map_mono h.1, Submodule.map_mono h.2⟩

lemma unit_surjective {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B)
    (hf : Function.Surjective f) (V : ModuleCat.{u} R) : Function.Surjective (unitMap f V) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    obtain ⟨r, hr⟩ := hf b
    refine ⟨r • x, ?_⟩
    rw [map_smul]
    change f r • Difference.unitTensor f x = _
    have hm := ModuleCat.ExtendScalars.smul_tmul f (show B from b) (1 : B) x
    rw [mul_one] at hm
    exact hr ▸ hm
  | add x y hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨v + w, map_add _ _ _⟩

lemma chart_numerator {R : Type u} [CommRing R] (d : R) {N V : ModuleCat.{u} R}
    {E : ModuleCat.{u} (Localization.Away d)} (i : N ⟶ V) (ev : (invert d).obj V ⟶ E)
    [IsIso ((invert d).map i)] [IsIso ev] (y : E) :
    ∃ k : ℕ, ∃ x : N, ev (toInvert d V (i x)) = toLoc d (d ^ k) • y := by
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso ev).2 y
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso ((invert d).map i)).2 z
  obtain ⟨k, x, hx⟩ := exists_pow_smul_eq d N w
  refine ⟨k, x, ?_⟩
  change ev ((invert d).map i (toInvert d N x)) = _
  rw [← hx, map_smul, map_smul, hw, hz]

lemma uniform_power {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Finite R V] (d : R) (S : Submodule R V) (h : ∀ x : V, ∃ k : ℕ, d ^ k • x ∈ S) :
    ∃ k : ℕ, ∀ x : V, d ^ k • x ∈ S := by
  classical
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top (R := R) (M := V))
  let k := t.sup (fun y => (h y).choose)
  refine ⟨k, fun y => ?_⟩
  have hy : y ∈ Submodule.span R (↑t : Set V) := ht.symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz => exact Difference.raiseExponent (Finset.le_sup (f := fun y => (h y).choose) hz) (h z).choose_spec
  | zero => rw [smul_zero]; exact S.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact S.smul_mem _ hx

end PrimitivePurity.Proof.Infinite.MinimalLemmas.MinimalLattice

namespace PrimitivePurity.Proof.Infinite
open MinimalLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open MinimalLattice

lemma pulled_sInf_of_inputs {R : Type u} [CommRing R] (φ : R →+* R) (hf : φ.Finite)
    (hpj : Module.Projective R (scalarModule φ)) {V : ModuleCat.{u} R} (C : Set (Submodule R V)) :
    pulled φ (sInf C) = ⨅ S : C, pulled φ S.val := by
  let : Module.Finite R (scalarModule φ) := hf
  have mem (S : Submodule R V) (z : (extSc φ).obj V) :
      z ∈ pulled φ S ↔ ∀ f : scalarModule φ →ₗ[R] R, contract f V z ∈ S :=
    tensor_member S z
  ext z
  simp only [mem, Submodule.mem_sInf, Submodule.mem_iInf, Subtype.forall]
  exact ⟨fun h S hS f => h f S hS, fun h f S hS => h S hS f⟩

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.MinimalLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open MinimalLattice

private lemma twist_regular (P : OrientedTransversalRegularPrism p A) (k : ℕ)
    (V : ModuleCat.{u} (P.ModP k)) (hd : IsSMulRegular V (P.dModP k)) :
    IsSMulRegular ((extSc (P.φModP k)).obj V) (P.dModP k) := by
  let d := P.dModP k
  let φ := P.φModP k
  have hreg := Difference.regular_extend φ (P.φModP_flat _) V hd
  have he := (P.φModP_pow_eq k d).trans (pow_mul d p (p ^ k)).symm
  have hr' := hreg.pow (p ^ k)
  change IsSMulRegular ((extSc φ).obj V) (φ d ^ (p ^ k)) at hr'
  rw [show φ d ^ (p ^ k) = d ^ (p * p ^ k) from he] at hr'
  have hpos : 0 < p * p ^ k := Nat.mul_pos (Fact.out : p.Prime).pos (pow_pos (Fact.out : p.Prime).pos _)
  exact (IsSMulRegular.pow_iff hpos).mp hr'

private lemma unit_twist_d (P : OrientedTransversalRegularPrism p A) (k : ℕ) :
    IsUnit (frobToLoc (P.φModP k) (P.dModP k) (P.dModP k)) := by
  have hu : IsUnit (toLoc (P.dModP k) (P.dModP k)) := IsLocalization.Away.algebraMap_isUnit _
  exact (RingHom.congr_fun (P.frobData k).toLoc_comp (P.dModP k)).symm ▸ hu.map (P.φModPLoc k)

private lemma intersect_mod (P : OrientedTransversalRegularPrism p A) (k : ℕ)
    (M : WeakFrobMod (P.frobData k).φB (P.dModP k)) (a b : ℤ)
    (hM : HasHeight _ _ M a b) (C : Submodule (P.ModP k) M.M → Prop)
    (hC : ∀ S, C S → ∃ (N : WeakFrobMod (P.φModP k) (P.dModP k)) (i : N ⟶ M),
      HasHeight _ _ N a b ∧ Function.Injective i.hom.hom ∧
      IsIso ((invert (P.dModP k)).map i.hom) ∧ LinearMap.range i.hom.hom = S)
    (hb : ∃ r : ℕ, ∀ y : M.M, P.dModP k ^ r • y ∈ sInf {S | C S})
    (hpull : pulled (P.φModP k) (sInf {S | C S}) = ⨅ t : {S // C S}, pulled (P.φModP k) t.val) :
    ∃ (N : WeakFrobMod (P.φModP k) (P.dModP k)) (i : N ⟶ M), HasHeight _ _ N a b ∧
      Function.Injective i.hom.hom ∧ IsIso ((invert (P.dModP k)).map i.hom) ∧
        LinearMap.range i.hom.hom = sInf {S | C S} := by
  let := Bridge.noetherian_modP P k
  exact intersect_height (φ := P.φModP k) (M := M) hM (unit_twist_d P k)
    (twist_regular P k M.M hM.2.2.1) {S | C S} hC hb hpull

private def prismFull (P : OrientedTransversalRegularPrism p A) (k : ℕ)
    (M : WeakFrobMod (P.φModP k) (P.dModP k)) (a b : ℤ) (S : Submodule (P.ModP k) M.M) : Prop :=
  ∃ (N : WeakFrobMod (P.φModP k) (P.dModP k)) (i : N ⟶ M), HasHeight _ _ N a b ∧
    Function.Injective i.hom.hom ∧ IsIso ((invert (P.dModP k)).map i.hom) ∧ LinearMap.range i.hom.hom = S

private def minClaim (P : OrientedTransversalRegularPrism p A) (k : ℕ)
    (M : WeakFrobMod (P.φModP k) (P.dModP k)) (a b : ℤ) (C : Submodule (P.ModP k) M.M → Prop)
    (K : Submodule (P.ModP k) M.M) : Prop :=
  HasHeight _ _ M a b → (∃ r : ℕ, ∀ y : M.M, P.dModP k ^ r • y ∈ K) →
    (pulled (P.φModP k) K = ⨅ t : {S // C S}, pulled (P.φModP k) t.val) → C K

private lemma minClaim_prism (P : OrientedTransversalRegularPrism p A) (k : ℕ)
    (M : WeakFrobMod (P.φModP k) (P.dModP k)) (a b : ℤ)
    (C : Submodule (P.ModP k) M.M → Prop) (hC : C = prismFull P k M a b)
    (K : Submodule (P.ModP k) M.M) (hK : K = sInf {S | C S}) : minClaim P k M a b C K := by
  subst C K
  intro hM hb hpull
  exact intersect_mod P k M a b hM _ (fun _ h => h) hb hpull

private lemma levelFull_eq (X : InfFrobTupleCat P) (a b : ℤ) (n : ℕ) :
    fullHeight X n a b = prismFull P (n+1) (level X n) a b := rfl

private lemma minimum_eq (X : InfFrobTupleCat P) (a b : ℤ) (n : ℕ) :
    minimum X n a b = sInf {S : space X n | fullHeight X n a b S} := rfl

private def prismMinimum (P : OrientedTransversalRegularPrism p A) (k : ℕ)
    (M : WeakFrobMod (P.φModP k) (P.dModP k)) (a b : ℤ) :=
  sInf {S | prismFull P k M a b S}

private lemma prismClaim (P : OrientedTransversalRegularPrism p A) (k : ℕ)
    (M : WeakFrobMod (P.φModP k) (P.dModP k)) (a b : ℤ) :
    minClaim P k M a b (prismFull P k M a b) (prismMinimum P k M a b) :=
  minClaim_prism P k M a b _ rfl _ rfl

private lemma min_special (X : InfFrobTupleCat P) (a b : ℤ) (n : ℕ) :
    minClaim P (n+1) (level X n) a b (prismFull P (n+1) (level X n) a b)
      (prismMinimum P (n+1) (level X n) a b) :=
  prismClaim P (n+1) (level X n) a b

private def predicateInf {L : Type*} [CompleteLattice L] (C : L → Prop) : L := sInf {x | C x}

private lemma prismMinimum_eq (P : OrientedTransversalRegularPrism p A) (k : ℕ)
    (M : WeakFrobMod (P.φModP k) (P.dModP k)) (a b : ℤ) :
    predicateInf (prismFull P k M a b) = prismMinimum P k M a b := rfl

private lemma levelMinimum_eq (X : InfFrobTupleCat P) (a b : ℤ) (n : ℕ) :
    minimum X n a b = prismMinimum P (n+1) (level X n) a b :=
  (minimum_eq X a b n).trans ((congrArg (predicateInf (L := space X n)) (levelFull_eq X a b n)).trans
    (prismMinimum_eq P (n+1) (level X n) a b))

private lemma min_transferred (X : InfFrobTupleCat P) (a b : ℤ) (n : ℕ) :
    minClaim P (n+1) (level X n) a b (fullHeight X n a b) (minimum X n a b) := by
  rw [levelFull_eq, levelMinimum_eq]
  exact min_special X a b n

end PrimitivePurity.Proof.Infinite.MinimalLemmas

namespace PrimitivePurity.Proof.Infinite
open MinimalLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open MinimalLattice

lemma minimum_fullHeight_of_inputs (X : InfFrobTupleCat P) (a b : ℤ) (n : ℕ)
    (hM : HasHeight _ _ (level X n) a b)
    (hb : ∃ r : ℕ, ∀ y : (level X n).M, P.dModP (n+1) ^ r • y ∈ minimum X n a b)
    (hpull : pulled (P.φModP (n+1)) (minimum X n a b) =
      ⨅ S : {S : space X n // fullHeight X n a b S}, pulled (P.φModP (n+1)) S.val) :
    fullHeight X n a b (minimum X n a b) := by
  exact min_transferred X a b n hM hb hpull

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma minimum_fullHeight (hφ : P.φ.Finite) (X : InfFrobTupleCat P) (a b : ℤ)
    (hab : a ≤ b) (h : X.HasHeight a b) (n : ℕ) : fullHeight X n a b (minimum X n a b) :=
  minimum_fullHeight_of_inputs X a b n (level_height X a b hab h n) (power_in_minimum X a b hab h n)
    (pulled_sInf_of_inputs _ (finite_frob_mod P hφ _) (projective_frob_mod P hφ _) _)

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite.MinimalLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open MinimalLattice

private def lowerRing (P : OrientedTransversalRegularPrism p A) (n : ℕ) :
    P.ModP (n+1+1) →+* P.ModP (n+1) :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ _)))

private def lowerMap (X : InfFrobTupleCat P) (n : ℕ) :
    (level X (n+1)).M →ₛₗ[lowerRing P n] (level X n).M :=
  semilinearFactor (π P (n+1)) (π P n) (lowerRing P n) (fun _ => rfl) Ideal.Quotient.mk_surjective
    (level X (n+1)).M (level X n).M (transition X n)

private instance lowerRing_surj (P : OrientedTransversalRegularPrism p A) (n : ℕ) :
    RingHomSurjective (lowerRing P n) := ⟨Ideal.Quotient.factor_surjective _⟩

private abbrev normValue (X : InfFrobTupleCat P) (c e : ℤ) (hce : c ≤ e)
    (h : X.HasHeight c e) (k : ℕ) (x : (level X k).M) : (level X k).M :=
  (finitePair X c e hce h k).forward (unitMap P.φ (levelRes X k) x)

private lemma normValue_spec (X : InfFrobTupleCat P) (c e : ℤ) (hce : c ≤ e)
    (h : X.HasHeight c e) (k : ℕ) (x : (level X k).M) :
    (level X k).frob (Difference.unitTensor (frobToLoc (P.φModP (k+1)) (P.dModP (k+1))) x) =
      weighted (P.dModP (k+1)) (level X k).M c (normValue X c e hce h k x) :=
  (finite_pair_of_inputs X k c e (level_height X c e hce h k)).choose_spec x

private def fullForm {R : Type u} [CommRing R] {φ : R →+* R} {d : R} (M : WeakFrobMod φ d)
    (a b : ℤ) (S : Submodule R M.M) : Prop :=
  ∃ (N : WeakFrobMod φ d) (i : N ⟶ M), HasHeight _ _ N a b ∧ Function.Injective i.hom.hom ∧
    IsIso ((invert d).map i.hom) ∧ LinearMap.range i.hom.hom = S

private def actionBounds {R : Type u} [CommRing R] {φ : R →+* R} {d : R}
    (M : WeakFrobMod φ d) (S : Submodule R M.M) (a b : ℤ) : Prop :=
  (∀ x ∈ S, ∃ v ∈ pulled φ S, action M v = weighted d M.M b x) ∧
  (∀ v ∈ pulled φ S, ∃ x ∈ S, action M v = weighted d M.M a x)

private lemma form_eq (X : InfFrobTupleCat P) (n : ℕ) (a b : ℤ) :
    fullForm (level X n) a b = fullHeight X n a b := rfl

private lemma transport_lattice_bounds {R B : Type u} [CommRing R] [CommRing B]
    {φ : R →+* R} {ψ : B →+* B} {d : R} {e : B}
    (M : WeakFrobMod φ d) (N : WeakFrobMod ψ e) {ρ : R →+* B} [RingHomSurjective ρ]
    (t : M.M →ₛₗ[ρ] N.M) (he : ρ d = e) (S : Submodule R M.M) (a b c : ℤ)
    (hd : IsSMulRegular M.M d) (he' : IsSMulRegular N.M e)
    (F : M.M → M.M) (G : N.M → N.M) (hc : ∀ x, t (F x) = G (t x))
    (hF : ∀ x, M.frob (Difference.unitTensor (frobToLoc φ d) x) = weighted d M.M c (F x))
    (hG : ∀ x, N.frob (Difference.unitTensor (frobToLoc ψ e) x) = weighted e N.M c (G x))
    (hS : fullForm M a b S) : actionBounds N (S.map t) a b := by
  let l := min a (min b c)
  have hla : l ≤ a := min_le_left ..
  have hlb : l ≤ b := (min_le_right ..).trans (min_le_left ..)
  have hlc : l ≤ c := (min_le_right ..).trans (min_le_right ..)
  apply (normalized_bounds (S.map t) a b c l hla hlb hlc he' G hG).mpr
  apply transfer_bounds t S d e he F G hc
  obtain ⟨L, i, hL, hi, _, rfl⟩ := hS
  exact (normalized_bounds _ a b c l hla hlb hlc hd F hF).mp (full_bounds i hi hL)

private lemma norm_compatible (X : InfFrobTupleCat P) (c e : ℤ) (hce : c ≤ e)
    (h : X.HasHeight c e) (n : ℕ) (x : (level X (n+1)).M) :
    lowerMap X n (normValue X c e hce h (n+1) x) = normValue X c e hce h n (lowerMap X n x) :=
  ConcreteCategory.congr_hom (finitePair_compatible X c e hce h n).1 (unitMap P.φ (levelRes X (n+1)) x)

private lemma model_bounds (X : InfFrobTupleCat P) (n : ℕ) (a b c e : ℤ) (hce : c ≤ e)
    (h : X.HasHeight c e) (S : space X (n+1)) (hS : fullForm (level X (n+1)) a b S) :
    actionBounds (level X n) (S.map (lowerMap X n)) a b :=
  transport_lattice_bounds (level X (n+1)) (level X n) (lowerMap X n) rfl S a b c
    (level_height X c e hce h (n+1)).2.2.1 (level_height X c e hce h n).2.2.1
    (normValue X c e hce h (n+1)) (normValue X c e hce h n) (norm_compatible X c e hce h n)
    (normValue_spec X c e hce h (n+1)) (normValue_spec X c e hce h n) hS

private lemma level_bounds (X : InfFrobTupleCat P) (a b : ℤ) (n : ℕ) (S : space X (n+1))
    (hS : fullHeight X (n+1) a b S) : actionBounds (level X n) (S.map (lowerMap X n)) a b := by
  obtain ⟨c,e,hce,h⟩ := exists_height X
  exact model_bounds X n a b c e hce h S (Eq.mp (congrFun (form_eq X (n+1) a b).symm S) hS)

private lemma residueEt_surjective (X : InfFrobTupleCat P) (n : ℕ) :
    Function.Surjective (residueEt X n) :=
  unit_surjective _ ((P.quotAEtEquiv (n+1)).surjective.comp Ideal.Quotient.mk_surjective) _

private lemma residueEt_pow (X : InfFrobTupleCat P) (n k : ℕ) (x : X.obj.et.M) :
    residueEt X n (P.dEt ^ k • x) =
      toLoc (P.dModP (n+1)) (P.dModP (n+1) ^ k) • residueEt X n x := by
  change unitMap _ _ _ = _
  rw [map_smul]
  change (P.reduceEt (n+1)) (P.dEt ^ k) • residueEt X n x = _
  rw [map_pow, P.reduceEt_algebraMap, map_pow]

private def gen {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {V : ModuleCat.{u} R}
    (x : V) : (extSc f).obj V := unitMap f V x

section FiniteNumerators
set_option maxRecDepth 4096
section FiniteEvaluation
variable {R : Type u} [CommRing R] {ι : Type u} {d : R}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    (D : FrobData d T) (h : Core d T) (Y : FrobTuple D)

private def chartEtEval : (invert d).obj (frobObject D h Y).M ⟶ Y.obj.et.M :=
  Proof.etEval (underlying Y).obj

private lemma chartEtEval_iso : IsIso (chartEtEval D h Y) := by
  let := h.finiteIndex
  exact Proof.etEval_isIso (underlying Y).obj

private def chartCoord (z : (frobObject D h Y).M) : Y.obj.et.M := z.val

private lemma chartEtEval_unit (z : (frobObject D h Y).M) :
    chartEtEval D h Y (gen (toLoc d) z) = chartCoord D h Y z :=
  ConcreteCategory.congr_hom (Proof.etEval_unit (underlying Y).obj) z

end FiniteEvaluation

private lemma et_chart_iso {R : Type u} [CommRing R] {ι : Type u} {d : R}
    {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    (D : FrobData d T) (h : Core d T) (Y : FrobTuple D) :
    ∃ c : (invert d).obj (frobObject D h Y).M ⟶ Y.obj.et.M, IsIso c ∧
      ∀ z : (frobObject D h Y).M, c (gen (toLoc d) z) = z.val :=
  ⟨chartEtEval D h Y, chartEtEval_iso D h Y, chartEtEval_unit D h Y⟩

private lemma finite_et_chart (X : InfFrobTupleCat P) (n : ℕ) :
    ∃ c : (invert (P.dModP (n+1))).obj (level X n).M ⟶ residueEtModule X n, IsIso c ∧
      ∀ z : (level X n).M, c (gen (toLoc (P.dModP (n+1))) z) = coord X n z :=
  et_chart_iso (P.frobData (n+1)) (Bridge.core P (n+1)) (tupleLevel X (n+1))

private lemma chart_nums {R : Type u} [CommRing R] {φ : R →+* R} {d : R}
    (M : WeakFrobMod φ d) (E : ModuleCat.{u} (Localization.Away d)) (q : M.M → E)
    (hc : ∃ c : (invert d).obj M.M ⟶ E, IsIso c ∧ ∀ z : M.M, c (gen (toLoc d) z) = q z)
    (a b : ℤ) (S : Submodule R M.M) (hs : fullForm M a b S) (y : E) :
    ∃ k : ℕ, ∃ x : S, q x.val = toLoc d (d ^ k) • y := by
  obtain ⟨c, hi, hu⟩ := hc
  obtain ⟨N,i,_,_,hl,rfl⟩ := hs
  obtain ⟨k,z,hz⟩ := @chart_numerator R _ d N.M M.M E i.hom c hl hi y
  exact ⟨k, ⟨i.hom z,z,rfl⟩, (hu (i.hom z)).symm.trans hz⟩

private lemma full_coord (X : InfFrobTupleCat P) (n : ℕ) {a b : ℤ} (S : space X n)
    (hs : fullHeight X n a b S) (y : residueEtModule X n) :
    ∃ k : ℕ, ∃ x : S, coord X n x.val = toLoc (P.dModP (n+1)) (P.dModP (n+1) ^ k) • y :=
  chart_nums (level X n) (residueEtModule X n) (coord X n) (finite_et_chart X n) a b S
    (Eq.mp (congrFun (form_eq X n a b).symm S) hs) y

private lemma image_power (X : InfFrobTupleCat P) (n : ℕ) {a b : ℤ} (S : space X (n+1))
    (hS : fullHeight X (n+1) a b S) (y : (level X n).M) :
    ∃ k : ℕ, P.dModP (n+1) ^ k • y ∈ S.map (lowerMap X n) := by
  obtain ⟨e, he⟩ := residueEt_surjective X n (coord X n y)
  obtain ⟨k, x, hx⟩ := full_coord X (n+1) S hS (residueEt X (n+1) e)
  refine ⟨k, x.val, x.property, Subtype.ext ?_⟩
  have h := (exists_transition X n).choose_spec x.val (P.dEt ^ k • e)
    (hx.trans (residueEt_pow X (n+1) k e).symm)
  exact h.trans ((residueEt_pow X n k e).trans
    (congrArg (toLoc (P.dModP (n+1)) (P.dModP (n+1) ^ k) • ·) he))

end FiniteNumerators

private lemma image_height_mod (P : OrientedTransversalRegularPrism p A) (k : ℕ)
    (M : WeakFrobMod (P.φModP k) (P.dModP k)) (a b : ℤ) (hab : a ≤ b)
    {c e : ℤ} (hM : HasHeight _ _ M c e) (T : Submodule (P.ModP k) M.M)
    (hpow : ∀ y : M.M, ∃ j : ℕ, P.dModP k ^ j • y ∈ T)
    (hb : actionBounds M T a b) : fullForm M a b T := by
  obtain ⟨lo, hi⟩ := hb
  let := Bridge.noetherian_modP P k
  let : Module.Finite (P.ModP k) M.M := hM.2.1.1
  obtain ⟨r, hr⟩ := uniform_power _ T hpow
  have hu : IsUnit (toLoc (P.dModP k) (P.dModP k)) := IsLocalization.Away.algebraMap_isUnit _
  exact height_submodule hab hM.2.1.2 hM.2.2.1 T inferInstance
    (scaled_incl_isIso T _ hr _ (by rw [map_pow]; exact hu.pow r))
    (scaled_incl_isIso T _ hr _ (by rw [map_pow]; exact (unit_twist_d P k).pow r)) lo hi

private lemma image_set {R B V W : Type u} [CommRing R] [CommRing B] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module B W] {ρ : R →+* B} [RingHomSurjective ρ]
    (t : V →ₛₗ[ρ] W) (S : Submodule R V) :
    (S.map t : Set W) = Set.range (fun x : S => t x.val) := by
  ext z
  exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩, fun ⟨x, he⟩ => ⟨x.val, x.property, he⟩⟩

end PrimitivePurity.Proof.Infinite.MinimalLemmas

namespace PrimitivePurity.Proof.Infinite
open MinimalLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open MinimalLattice

/-- The image under reduction spans after localization and inherits both bounds. -/
lemma image_fullHeight_of_inputs (X : InfFrobTupleCat P) (a b : ℤ) (n : ℕ) (S : space X (n+1))
    (hS : fullHeight X (n+1) a b S) :
    ∃ T : space X n, fullHeight X n a b T ∧
      (T : Set (level X n).M) = Set.range (fun x : S => transition X n x.val) := by
  obtain ⟨c, e, hce, h⟩ := exists_height X
  have hab : a ≤ b := by
    obtain ⟨_, _, hN, _⟩ := hS
    exact hN.1
  let T := S.map (lowerMap X n)
  have hT := image_height_mod P (n+1) (level X n) a b hab (level_height X c e hce h n) T
    (image_power X n S hS) (level_bounds X a b n S hS)
  exact ⟨T, Eq.mp (congrFun (form_eq X n a b) T) hT, image_set (lowerMap X n) S⟩

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof.Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

lemma lift_minimum (hφ : P.φ.Finite) (X : InfFrobTupleCat P) (a b : ℤ)
    (hab : a ≤ b) (h : X.HasHeight a b) (n : ℕ) (x : minimum X n a b) :
    ∃ y : minimum X (n+1) a b, transition X n y.val = x.val := by
  obtain ⟨T, hT, he⟩ := image_fullHeight_of_inputs X a b n _ (minimum_fullHeight hφ X a b hab h _)
  have hx : x.val ∈ T := (sInf_le (show fullHeight X n a b T from hT) : minimum X n a b ≤ T) x.property
  change x.val ∈ (T : Set (level X n).M) at hx
  rw [he] at hx
  exact hx

/-- Dependent recursion uses only the ability to lift each point of the chosen subsets. -/
lemma compatible_sequence_of_inputs {V : ℕ → Type u} (t : ∀ n, V (n+1) → V n)
    (K : ∀ n, Set (V n)) (hl : ∀ n (x : K n), ∃ y : K (n+1), t n y.val = x.val)
    (x : K 0) : ∃ z : ∀ n, V n, z 0 = x.val ∧ ∀ n, t n (z (n+1)) = z n := by
  let s : (n : ℕ) → K n := Nat.rec (motive := fun n => ↥(K n)) x
    (fun n y => (hl n y).choose)
  exact ⟨fun n => (s n).val, rfl, fun n => (hl n (s n)).choose_spec⟩

lemma minimum_lifts (hφ : P.φ.Finite) (X : InfFrobTupleCat P) (a b : ℤ)
    (hab : a ≤ b) (h : X.HasHeight a b) (x : minimum X 0 a b) :
    ∃ y : carrier X, reduction X 0 y = x.val := by
  obtain ⟨z, hz, hc⟩ := compatible_sequence_of_inputs (V := fun n => ↥(levelRes X n))
    (fun n y => transition X n y) (fun n => (minimum X n a b : Set (level X n).M))
    (lift_minimum hφ X a b hab h) x
  obtain ⟨y, hy, _⟩ := limit_eq X z hc
  exact ⟨y, (hy 0).trans hz⟩

/-- At level one, the same submodule both contains a uniform power of the ambient
lattice and consists entirely of points with compatible lifts. -/
lemma exists_liftable_lattice (hφ : P.φ.Finite) (X : InfFrobTupleCat P) :
    ∃ S : space X 0,
      (∃ r : ℕ, ∀ y : (level X 0).M, P.dModP (0+1) ^ r • y ∈ S) ∧
      ∀ z : S, ∃ x : carrier X, reduction X 0 x = z.val := by
  obtain ⟨a, b, hab, h⟩ := exists_height X
  exact ⟨minimum X 0 a b, power_in_minimum X a b hab h 0, minimum_lifts hφ X a b hab h⟩

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof
namespace Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-! Assembly for Ogus.tex 2135–2148, with the finite Frobenius
hypothesis of V10. All maps are induced by the two equalizer projections. -/
lemma et_isIso (hφ : P.φ.Finite) (X : InfFrobTupleCat P) : IsIso (etEval X) := by
  obtain ⟨S, hb, hl⟩ := exists_liftable_lattice hφ X
  exact et_isIso_of_inputs X (et_mod_surjective_of_inputs X S hb hl)

end Infinite
end PrimitivePurity.Proof

namespace PrimitivePurity.Proof.Infinite.MinimalLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open MinimalLattice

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

section Charts
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]

private lemma square_gen (f : R →+* S) (g : S →+* A) (j : R →+* C) (k : C →+* A)
    (sq : g.comp f = k.comp j) {V : ModuleCat.{u} R} (x : V) :
    (((ModuleCat.extendScalarsComp f g).symm ≪≫ eqToIso (congrArg extSc.{u} sq) ≪≫
      ModuleCat.extendScalarsComp j k).hom.app V) (gen g (gen f x)) = gen k (gen j x) := by
  change (ModuleCat.extendScalarsComp j k).hom.app V
    ((eqToHom (congrArg extSc.{u} sq)).app V ((ModuleCat.extendScalarsComp f g).inv.app V _)) = _
  rw [gen_comp_inv, gen_cast sq, gen_comp]

private lemma gen_smul (f : R →+* S) {V : ModuleCat.{u} R} (r : R) (x : V) :
    gen f (r • x) = f r • gen f x := (unitMap f V).hom.map_smul r x

end Charts

section Charts
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}

/-- The map on already-localized elements induced by a base change. -/
private def locGen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (z : (invert r).obj V) : (invert s).obj ((extSc f).obj V) :=
  (baseChangeInvertIso f he).hom.app V (gen (locHom f he) z)

private lemma locGen_gen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R} (v : V) :
    locGen f he (gen (toLoc r) v) = gen (toLoc s) (gen f v) :=
  square_gen _ _ _ _ (locHom_comp_toLoc f he) v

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
  have e : (baseChangeFrobIso f hf he).hom.app N.M u = gen k (V := (frobPullbackInvert φ r).obj N.M) v :=
    square_gen f (frobToLoc ψ s) (frobToLoc φ r) k (locHom_comp_frobToLoc f hf he).symm x
  refine (changed_frob_apply f hf he N u).trans ?_
  exact congrArg (fun z => (baseChangeInvertIso f he).hom.app N.M z)
    ((congrArg (fun z => (extSc k).map N.frob z) e).trans (gen_map k N.frob v))

private lemma locGen_natural (f : R →+* S) (he : f r = s) {V W : ModuleCat.{u} R}
    (g : V ⟶ W) (z : (invert r).obj V) :
    locGen f he ((invert r).map g z) = (invert s).map ((extSc f).map g) (locGen f he z) :=
  ConcreteCategory.congr_hom ((baseChangeInvertIso f he).hom.naturality g) (gen (locHom f he) z)

end Charts

private def evalLoc (X : InfFrobTupleCat P) (z : (invert P.d).obj (carrier X)) :
    (invert P.dEt).obj X.obj.et.M :=
  (invert P.dEt).map (etEval X) (locGen (algebraMap A P.AEt) rfl z)

private lemma evalLoc_gen (X : InfFrobTupleCat P) (x : carrier X) :
    evalLoc X (gen (toLoc P.d) x) = gen (toLoc P.dEt) (etValue X x) := by
  rw [evalLoc, locGen_gen, gen_map]
  exact congrArg (gen (toLoc P.dEt) (V := X.obj.et.M)) (ConcreteCategory.congr_hom (et_unit X) x)

private lemma evalLoc_injective (X : InfFrobTupleCat P) : Function.Injective (evalLoc X) := by
  let L := Localization.Away P.d
  let H : (invert P.d).obj (carrier X) →+ (invert P.dEt).obj X.obj.et.M :=
    (((invert P.dEt).map (etEval X)).hom.toAddMonoidHom.comp
      ((baseChangeInvertIso (algebraMap A P.AEt) (d := P.d) rfl).hom.app (carrier X)).hom.toAddMonoidHom).comp
        (unitMap (locHom (algebraMap A P.AEt) (d := P.d) rfl) _).hom.toAddMonoidHom
  change Function.Injective H
  apply (injective_iff_map_eq_zero H).mpr
  intro z hz
  obtain ⟨k, x, he⟩ := exists_pow_smul_eq P.d (carrier X) z
  have hh : evalLoc X (gen (toLoc P.d) x) = 0 := by
    change evalLoc X (toInvert P.d (carrier X) x) = 0
    rw [← he, evalLoc, locGen_smul, map_smul]
    change _ • H z = 0
    rw [hz, smul_zero]
  have hu : IsUnit P.dEt := (IsLocalization.Away.algebraMap_isUnit (S := L) P.d).map (algebraMap L P.AEt)
  let _ := unit_invert_isIso P.dEt hu X.obj.et.M
  rw [evalLoc_gen] at hh
  have hy : etValue X x = 0 :=
    (ConcreteCategory.bijective_of_isIso (toInvert P.dEt X.obj.et.M)).1
      (hh.trans (toInvert P.dEt X.obj.et.M).hom.map_zero.symm)
  have hx : x = 0 := etValue_injective X (hy.trans (etValue X).hom.map_zero.symm)
  rw [hx, map_zero] at he
  have hu' : IsUnit (toLoc P.d (P.d ^ k)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit P.d).pow k
  exact hu'.smul_left_cancel.mp (he.trans (smul_zero (A := (invert P.d).obj (carrier X)) (toLoc P.d (P.d ^ k))).symm)

set_option maxRecDepth 4096 in
private lemma evalLoc_frob (hφ : P.φ.Finite) (X : InfFrobTupleCat P) (x : carrier X) :
    evalLoc X ((object hφ X).frob (gen (frobToLoc P.φ P.d) x)) =
      X.obj.et.frob (gen (frobToLoc P.φEt P.dEt) (etValue X x)) := by
  have he := ConcreteCategory.congr_hom (et_equivariant hφ X)
    (gen (frobToLoc P.φEt P.dEt) (gen (algebraMap A P.AEt) x))
  have hg := changed_frob_gen (algebraMap A P.AEt) P.algebraMap_comp_φEt
    (r := P.d) rfl (object hφ X) x
  have h₁ := congrArg ((invert P.dEt).map (etEval X)) hg.symm
  have h₂ := congrArg (fun y : X.obj.et.M => X.obj.et.frob (gen (frobToLoc P.φEt P.dEt) y))
    (show etEval X (gen (algebraMap A P.AEt) x) = etValue X x from ConcreteCategory.congr_hom (et_unit X) x)
  exact h₁.trans (he.symm.trans h₂)

private lemma evalLoc_natural {X Y : InfFrobTupleCat P} (f : X ⟶ Y)
    (z : (invert P.d).obj (carrier X)) :
    evalLoc Y ((invert P.d).map (map f) z) = (invert P.dEt).map f.hom.et.hom (evalLoc X z) := by
  rw [evalLoc, evalLoc, locGen_natural]
  have hh := congrArg (invert P.dEt).map (et_natural f)
  rw [Functor.map_comp, Functor.map_comp] at hh
  exact ConcreteCategory.congr_hom hh _

end PrimitivePurity.Proof.Infinite.MinimalLemmas

namespace PrimitivePurity.Proof.Infinite
open MinimalLemmas
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}
open MinimalLattice

lemma map_equivariant (hφ : P.φ.Finite) {X Y : InfFrobTupleCat P} (f : X ⟶ Y) :
    (frobPullbackInvert P.φ P.d).map (map f) ≫ (object hφ Y).frob =
      (object hφ X).frob ≫ (invert P.d).map (map f) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  apply evalLoc_injective Y
  change evalLoc Y ((object hφ Y).frob (gen _ (map f x))) =
    evalLoc Y ((invert P.d).map (map f) ((object hφ X).frob (gen _ x)))
  have hY := evalLoc_frob hφ Y (map f x)
  have hX := congrArg ((invert P.dEt).map f.hom.et.hom) (evalLoc_frob hφ X x)
  have h := ConcreteCategory.congr_hom f.hom.et.comm (gen (frobToLoc P.φEt P.dEt) (etValue X x))
  exact hY.trans (h.trans (hX.symm.trans (evalLoc_natural f _).symm))

end PrimitivePurity.Proof.Infinite

namespace PrimitivePurity.Proof
namespace Infinite
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

def weakFunctor (hφ : P.φ.Finite) : InfFrobTupleCat P ⥤ WeakFrobMod P.φ P.d where
  obj := object hφ
  map f := ⟨map f, map_equivariant hφ f⟩
  map_id _ := WeakFrobMod.hom_ext rfl
  map_comp _ _ := WeakFrobMod.hom_ext rfl

def functor (hφ : P.φ.Finite) : InfFrobTupleCat P ⥤ CohSatFrob P :=
  (IsSaturatedFrob P).lift (weakFunctor hφ) (fun X => ⟨object_strong hφ X, saturated X⟩)

def etIso (hφ : P.φ.Finite) (X : InfFrobTupleCat P) :
    (infEtBaseChange P).obj (object hφ X) ≅ X.obj.et :=
  WeakFrobMod.isoOfHom (@asIso _ _ _ _ (etEval X) (et_isIso hφ X)) (et_equivariant hφ X)

def eta (hφ : P.φ.Finite) :
    functor hφ ⋙ (IsSaturatedFrob P).ι ⋙ infEtBaseChange P ≅
      (IsInfFrobTuple P).ι ⋙ InfFrobTuple.etProjection P :=
  NatIso.ofComponents (etIso hφ) (fun f => WeakFrobMod.hom_ext (et_natural f))

def localMap (hφ : P.φ.Finite) (q : P.Ass) :
    functor hφ ⋙ (IsSaturatedFrob P).ι ⋙ infLocBaseChange P q ⟶
      (IsInfFrobTuple P).ι ⋙ InfFrobTuple.locProjection P q where
  app X := ⟨locEval X q, loc_equivariant hφ X q⟩
  naturality _ _ f := WeakFrobMod.hom_ext (loc_natural f q)

lemma comparison_range (hφ : P.φ.Finite) (X : InfFrobTupleCat P) :
    Function.Injective (infEtComparison P ((eta hφ).hom.app X)).hom ∧
      Set.range (infEtComparison P ((eta hφ).hom.app X)).hom = infIntersectionSet X.obj := by
  change Function.Injective (unitMap _ _ ≫ (res _).map (etEval X)).hom ∧
    Set.range (unitMap _ _ ≫ (res _).map (etEval X)).hom = _
  rw [et_unit X]
  exact ⟨etValue_injective X, etValue_range X⟩

lemma isIso_of_square_of_inputs {C : Type*} [Category* C] {U V W Z : C}
    (left : U ≅ V) (top : U ⟶ W) [IsIso top] (right : W ≅ Z)
    (bottom : V ⟶ Z) (comm : top ≫ right.hom = left.hom ≫ bottom) : IsIso bottom := by
  rw [(left.eq_inv_comp).mpr comm.symm]
  infer_instance

lemma overlap_isIso (hφ : P.φ.Finite) (X : InfFrobTupleCat P) (q : P.Ass) :
    IsIso ((P.locOverlap q).map ((localMap hφ q).app X)) := by
  let α := X.obj.glue q
  let e : ((P.etOverlap q).obj X.obj.et).M ≅ ((P.locOverlap q).obj (X.obj.loc q)).M :=
    ⟨α.hom.hom, α.inv.hom, congrArg WeakFrobMod.Hom.hom α.hom_inv_id,
      congrArg WeakFrobMod.Hom.hom α.inv_hom_id⟩
  let t := (P.locOverlap q).map ((localMap hφ q).app X)
  let _ := et_isIso hφ X
  have hi : IsIso t.hom := isIso_of_square_of_inputs
    ((infBaseChangeGlue P q).app (carrier X)) ((extSc (P.etToLocEt q)).map (etEval X))
    e t.hom (glue_square X q)
  exact (WeakFrobMod.isoOfHom (@asIso _ _ _ _ t.hom hi) t.comm).isIso_hom

lemma etProjection_injective {X Y : InfFrobTupleCat P} {f g : X ⟶ Y}
    (h : f.hom.et = g.hom.et) : f = g := by
  apply ObjectProperty.hom_ext
  apply InfFrobTuple.Hom.ext h
  funext q
  apply WeakFrobMod.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have he : (P.locOverlap q).map (f.hom.loc q) = (P.locOverlap q).map (g.hom.loc q) := by
    apply (cancel_epi (X.obj.glue q).hom).mp
    rw [← f.hom.comm q, ← g.hom.comm q, h]
  apply right_injective Y q
  exact ConcreteCategory.congr_hom (congrArg WeakFrobMod.Hom.hom he) (unitMap (P.locToLocEt q) _ x)

lemma faithful (hφ : P.φ.Finite) : (functor hφ).Faithful := by
  refine ⟨fun {X Y} f g he => ?_⟩
  apply etProjection_injective
  apply WeakFrobMod.hom_ext
  have hm : map f = map g := congrArg (fun z => z.hom.hom) he
  have hf := et_natural f
  rw [hm] at hf
  let _ := et_isIso hφ X
  exact (cancel_epi (etEval X)).mp (hf.symm.trans (et_natural g))

end Infinite
end PrimitivePurity.Proof

namespace PrimitivePurity.Proof.Infinite.AssemblyLemmas
section
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] {P : OrientedTransversalRegularPrism p A}

/-! Assemble the comparison square for Ogus.tex 2145–2147
using the underlying module maps before specializing the functor and its projections. -/
/-- The overlap square expressed in terms of the two underlying module maps. -/
private def moduleSquare (X : InfFrobTupleCat P) (q : P.Ass) (V : ModuleCat.{u} A)
    (e : (extSc (algebraMap A P.AEt)).obj V ⟶ X.obj.et.M)
    (l : (extSc (algebraMap A (P.ALoc q))).obj V ⟶ (X.obj.loc q).M) : Prop :=
  (extSc (P.etToLocEt q)).map e ≫ (X.obj.glue q).hom.hom =
    (infBaseChangeGlue P q).hom.app V ≫ (extSc (P.locToLocEt q)).map l

private theorem eval_square (X : InfFrobTupleCat P) (q : P.Ass) :
    moduleSquare X q (Infinite.carrier X) (Infinite.etEval X) (Infinite.locEval X q) :=
  Infinite.glue_square X q

private theorem comparison_square_iff (F : InfFrobTupleCat P ⥤ CohSatFrob P)
    (η : F ⋙ (IsSaturatedFrob P).ι ⋙ infEtBaseChange P ≅
      (IsInfFrobTuple P).ι ⋙ InfFrobTuple.etProjection P)
    (q : P.Ass) (ιq : F ⋙ (IsSaturatedFrob P).ι ⋙ infLocBaseChange P q ⟶
      (IsInfFrobTuple P).ι ⋙ InfFrobTuple.locProjection P q) (X : InfFrobTupleCat P) :
    (((P.etOverlap q).map (η.hom.app X)).hom ≫ (X.obj.glue q).hom.hom =
      (infBaseChangeGlue P q).hom.app (F.obj X).obj.M ≫ ((P.locOverlap q).map (ιq.app X)).hom) ↔
      moduleSquare X q (F.obj X).obj.M (η.hom.app X).hom (ιq.app X).hom :=
  Iff.rfl

end
end PrimitivePurity.Proof.Infinite.AssemblyLemmas

namespace PrimitivePurity.Proof
open Infinite.AssemblyLemmas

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
                  ((P.locOverlap q).map (ιq.app X)).hom := by
  refine ⟨Infinite.functor hφ, Infinite.faithful hφ, Infinite.object_height hφ,
    Infinite.eta hφ, Infinite.comparison_range hφ, ?_⟩
  intro q
  refine ⟨Infinite.localMap hφ q, fun X => ⟨Infinite.loc_injective X q, Infinite.overlap_isIso hφ X q, ?_⟩⟩
  exact (comparison_square_iff (Infinite.functor hφ) (Infinite.eta hφ) q
    (Infinite.localMap hφ q) X).mpr (eval_square X q)

end PrimitivePurity.Proof
end
end

/-! ### Elaboration of the theorem statement

`PrimitivePurity.Proofs.FiniteLevel` imports `Mathlib.Combinatorics.Quiver.ReflQuiver` (through StacksFrontier's depth
theory), whose instance `catToReflQuiver` gives a second route to `Quiver C` for a category `C`. The challenge file
`Challenge/Thm329.lean` imports only the definition files, not this one, so there morphisms elaborate through
`CategoryStruct.toQuiver`. Re-registering that instance at high priority, after every proof above, makes the
statement in `PrimitivePurity/Infinite/Statements/Thm329.lean`, which imports this file, elaborate to exactly the
term of the challenge file (checked by the comparator, see the README). -/
attribute [instance high] CategoryTheory.CategoryStruct.toQuiver
