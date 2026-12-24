import PrimitivePurity.Defs.CompletedFrobenius
import PrimitivePurity.Proofs.Prism.FrobeniusFlat
import PrimitivePurity.Proofs.Prism.MinimalPrimes
import PrimitivePurity.Proofs.Prism.Intersection
import PrimitivePurity.Defs.Reflexive
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.RingTheory.Regular.Free
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Proof of Theorem 3.23

This file proves both versions of Theorem 3.23 of arXiv:2606.22637v1. The statements, in
`PrimitivePurity/Statements/Thm323.lean` and `PrimitivePurity/Statements/Thm323Frobenius.lean`, are proved
by `exact Proof.primitivePurity P n` and `exact Proof.primitivePurity_frobenius P n` from this file.
Readers checking the statements do not need to read this file: Lean checks it. It was assembled
mechanically from separately checked lemma files during development, which is why it is long. -/

open CategoryTheory
noncomputable section
universe u
namespace PrimitivePurity.Proof

variable {B : Type u} [CommRing B] {ι : Type u}
variable {d : B} {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)]

abbrev Point (d : B) := (Ideal.span {d}).minimalPrimes
abbrev Stalk (q : Point d) := Localization.AtPrime (q : Ideal B)

-- q is an actual minimal prime of B/(d). T i is the COMPLETED factor.
structure Charts (d : B) (T : ι → Type u) [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)] where
  point : ι ≃ Point d
  toFactor : ∀ i, Stalk (point i) →+* T i
  overBase : ∀ i, (toFactor i).comp (algebraMap B _) = algebraMap B (T i)

def principalQuotMap {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C) (r : R) :
    R ⧸ Ideal.span {r} →+* C ⧸ Ideal.span {f r} :=
  Ideal.quotientMap _ f (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span (Set.mem_singleton _))

structure ChartFacts (c : Charts d T) : Prop where
  faithful : ∀ i, (c.toFactor i).FaithfullyFlat
  trunc : ∀ i (k : ℕ), Function.Bijective
    (principalQuotMap (c.toFactor i) ((algebraMap B (Stalk (c.point i)) d) ^ k))

structure Core (d : B) (T : ι → Type u) [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)] : Prop where
  finiteIndex : Finite ι
  noetherian : IsNoetherianRing B
  regular : IsSMulRegular B d
  regularFactor : ∀ i, IsSMulRegular (T i) (algebraMap B (T i) d)
  scalarIntersection : ∀ x : Localization.Away d,
    (∀ i, etMap d T i x ∈ Set.range (locMap d T i)) → ∃ b : B, toLoc d b = x
  charts : Subsingleton B ∨ ∃ c : Charts d T, ChartFacts c

structure FrobFacts (D : FrobData d T) : Prop where
  flat : D.φB.Flat
  radicals : ∀ s : B, (Ideal.span {D.φB s}).radical = (Ideal.span {s}).radical

abbrev res {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C) := ModuleCat.restrictScalars.{u} f
abbrev extSc {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C) := ModuleCat.extendScalars.{u} f
abbrev unitMap {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C) (V : ModuleCat.{u} R) :=
  (ModuleCat.extendRestrictScalarsAdj f).unit.app V

def inOverlap (X : WeakTuple d T) (i : ι) (x : X.et) :
    (invert (algebraMap B (T i) d)).obj (X.loc i) :=
  (X.glue i).hom (unitMap (etMap d T i) X.et x)

abbrev etRes (X : WeakTuple d T) := (res (toLoc d)).obj X.et

abbrev ambient (X : WeakTuple d T) (i : ι) :=
  (res (locMap d T i)).obj ((invert (algebraMap B (T i) d)).obj (X.loc i))

def overlapMap (X : WeakTuple d T) (i : ι) :
    etRes X ⟶ (res (algebraMap B (T i))).obj (ambient X i) :=
  (res (toLoc d)).map (unitMap (etMap d T i) X.et ≫ (res (etMap d T i)).map (X.glue i).hom) ≫
    (ModuleCat.restrictScalarsComp'App (toLoc d) (etMap d T i) _ rfl _).inv ≫
    (ModuleCat.restrictScalarsComp'App (algebraMap B (T i)) (locMap d T i) _
      (etMap_comp_algebraMap d T i) _).hom

-- Scalar compatibility for this B-action uses etMap_comp_algebraMap.
theorem intersection_smul (X : WeakTuple d T) (a : B) (x : etRes X)
    (hx : x ∈ intersectionSet d T X) :
    (a • x : etRes X) ∈ intersectionSet d T X := by
  intro i
  obtain ⟨v, hv⟩ := hx i
  let f := (res (algebraMap B (T i))).map (toInvert (algebraMap B (T i) d) (X.loc i))
  let v' : (res (algebraMap B (T i))).obj (X.loc i) := v
  refine ⟨(a • v' : (res (algebraMap B (T i))).obj (X.loc i)), ?_⟩
  change (overlapMap X i).hom (a • x) = f.hom (a • v')
  exact ((overlapMap X i).hom.map_smul a x).trans
    ((congrArg (fun w : (res (algebraMap B (T i))).obj (ambient X i) => a • w) hv).trans
      (f.hom.map_smul a v').symm)

def lattice (X : WeakTuple d T) : Submodule B (etRes X) where
  carrier := intersectionSet d T X
  zero_mem' i := ⟨0, ((overlapMap X i).hom.map_zero).trans
    (toInvert (algebraMap B (T i) d) (X.loc i)).hom.map_zero.symm⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨v, hv⟩ := hx i
    obtain ⟨w, hw⟩ := hy i
    refine ⟨v + w, ((overlapMap X i).hom.map_add x y).trans ?_⟩
    exact (congrArg₂ (fun (a b : ambient X i) => a + b) hv hw).trans
      ((toInvert (algebraMap B (T i) d) (X.loc i)).hom.map_add v w).symm
  smul_mem' := intersection_smul X

abbrev M (X : WeakTuple d T) : ModuleCat.{u} B := ModuleCat.of B (lattice X)

def inclusion (X : WeakTuple d T) : M X ⟶ etRes X := ModuleCat.ofHom (X := M X) (Y := etRes X) (lattice X).subtype

open scoped ChangeOfRings TensorProduct in
/-- Clearing denominators in `N[1/r] = R[1/r] ⊗_R N`: every element times some `r ^ k` is
`1 ⊗ n`. -/
private lemma exists_pow_smul_eq {R : Type u} [CommRing R] (r : R) (N : ModuleCat.{u} R)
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

/-- `B → B[1/d]` is injective when `d` is regular. -/
private lemma toLoc_injective (hd : IsSMulRegular B d) : Function.Injective (toLoc d) := by
  intro a b hab
  obtain ⟨⟨_, k, rfl⟩, hc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers d) (Localization.Away d)).mp hab
  exact (hd.pow k) hc

theorem map_mem {X Y : WeakTuple d T} (f : X ⟶ Y) (x : M X) :
    f.et (inclusion X x) ∈ lattice Y := by
  intro i
  have hx : ((x : etRes X) : X.et) ∈ intersectionSet d T X := x.2
  obtain ⟨v, hv⟩ := hx i
  refine ⟨(f.loc i) v, ?_⟩
  have h := congrArg (fun g => g.hom
    ((ModuleCat.extendRestrictScalarsAdj (etMap d T i)).unit.app X.et (x : etRes X))) (f.comm i)
  calc (Y.glue i).hom.hom ((ModuleCat.extendRestrictScalarsAdj (etMap d T i)).unit.app Y.et
          (f.et (inclusion X x)))
      = (Y.glue i).hom.hom ((ModuleCat.extendScalars (etMap d T i)).map f.et
          ((ModuleCat.extendRestrictScalarsAdj (etMap d T i)).unit.app X.et (x : etRes X))) := rfl
    _ = (ModuleCat.extendScalars (locMap d T i)).map (f.loc i)
          ((X.glue i).hom.hom ((ModuleCat.extendRestrictScalarsAdj (etMap d T i)).unit.app X.et
            (x : etRes X))) := h
    _ = (ModuleCat.extendScalars (locMap d T i)).map (f.loc i)
          ((ModuleCat.extendRestrictScalarsAdj (locMap d T i)).unit.app (X.loc i) v) := by
        rw [hv]
    _ = _ := rfl

def restrictMap {X Y : WeakTuple d T} (f : X ⟶ Y) : M X ⟶ M Y :=
  ModuleCat.ofHom ((((res (toLoc d)).map f.et).hom.comp (lattice X).subtype).codRestrict
    (lattice Y) (map_mem f))

def intersectionFunctor (d : B) (T : ι → Type u) [∀ i, CommRing (T i)] [∀ i, Algebra B (T i)] :
    WeakTuple d T ⥤ ModuleCat.{u} B where
  obj := M
  map := restrictMap
  map_id _ := rfl
  map_comp _ _ := rfl

def etEval (X : WeakTuple d T) : (invert d).obj (M X) ⟶ X.et :=
  ((ModuleCat.extendRestrictScalarsAdj (toLoc d)).homEquiv _ _).symm (inclusion X)

theorem etEval_unit (X : WeakTuple d T) :
    toInvert d (M X) ≫ (res (toLoc d)).map (etEval X) = inclusion X :=
  ((ModuleCat.extendRestrictScalarsAdj (toLoc d)).homEquiv _ _).apply_symm_apply (inclusion X)

-- R2. The coordinates are taken in a split ambient free S-module.
/-- The bound of `coordinate_bound` at one index `i`, for all large exponents. -/
private lemma coordinate_bound_at (X : Tuple d T) {r : ℕ}
    (j : X.obj.et →ₗ[Localization.Away d] (Fin r → Localization.Away d)) (i : ι) :
    ∃ K : ℕ, ∀ N, K ≤ N → ∀ x : M X.obj, ∀ a,
      etMap d T i (toLoc d (d ^ N) * j (inclusion X.obj x) a) ∈ Set.range (locMap d T i) := by
  let g : X.obj.et ⟶ (res (etMap d T i)).obj
      (ModuleCat.of (TInvD d T i) (Fin r → TInvD d T i)) :=
    ModuleCat.ofHom (Y := (res (etMap d T i)).obj
      (ModuleCat.of (TInvD d T i) (Fin r → TInvD d T i)))
      { toFun := fun e => ((fun a => etMap d T i (j e a)) : Fin r → TInvD d T i)
        map_add' := fun e e' => by
          funext a
          show etMap d T i (j (e + e') a) = etMap d T i (j e a) + etMap d T i (j e' a)
          rw [map_add, Pi.add_apply, map_add]
        map_smul' := fun s e => by
          funext a
          show etMap d T i (j (s • e) a) = etMap d T i s * etMap d T i (j e a)
          rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul] }
  let J := ((ModuleCat.extendRestrictScalarsAdj (etMap d T i)).homEquiv _ _).symm g
  have hJ : unitMap (etMap d T i) X.obj.et ≫ (res (etMap d T i)).map J = g :=
    ((ModuleCat.extendRestrictScalarsAdj (etMap d T i)).homEquiv _ _).apply_symm_apply g
  let ψ := (unitMap (locMap d T i) (X.obj.loc i) ≫
    (res (locMap d T i)).map ((X.obj.glue i).inv ≫ J)).hom
  have hψ : ∀ (x : M X.obj) (v : X.obj.loc i),
      (X.obj.glue i).hom.hom (unitMap (etMap d T i) X.obj.et (inclusion X.obj x)) =
        unitMap (locMap d T i) (X.obj.loc i) v →
      ∀ a, (ψ v : Fin r → TInvD d T i) a = etMap d T i (j (inclusion X.obj x) a) := by
    intro x v hv a
    have h1 : ψ v = J.hom ((X.obj.glue i).inv.hom (unitMap (locMap d T i) (X.obj.loc i) v)) :=
      rfl
    have h2 : (X.obj.glue i).inv.hom ((X.obj.glue i).hom.hom
        (unitMap (etMap d T i) X.obj.et (inclusion X.obj x))) =
          unitMap (etMap d T i) X.obj.et (inclusion X.obj x) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (X.obj.glue i).hom_inv_id) _
    have h3 : J.hom (unitMap (etMap d T i) X.obj.et (inclusion X.obj x)) =
        g.hom (inclusion X.obj x) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hJ) (inclusion X.obj x)
    rw [h1, ← hv, h2, h3]
    rfl
  have hfin : Module.Finite (T i) (X.obj.loc i) := (X.property.2 i).1
  obtain ⟨s, hs⟩ := hfin.fg_top
  obtain ⟨⟨_, K, rfl⟩, hK⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (algebraMap B (T i) d))
    (fun p : s × Fin r => (ψ (p.1 : X.obj.loc i) : Fin r → TInvD d T i) p.2)
  have hall : ∀ v : X.obj.loc i, ∀ a, locMap d T i (algebraMap B (T i) d ^ K) *
      (ψ v : Fin r → TInvD d T i) a ∈ (locMap d T i).range := by
    intro v
    have hv : v ∈ Submodule.span (T i) (s : Set (X.obj.loc i)) := hs ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem v hv =>
      intro a
      obtain ⟨t, ht⟩ := RingHom.mem_rangeS.mp (hK (⟨v, hv⟩, a))
      exact RingHom.mem_range.mpr ⟨t, by rw [ht, Algebra.smul_def]⟩
    | zero =>
      intro a
      rw [map_zero]
      show locMap d T i (algebraMap B (T i) d ^ K) * 0 ∈ _
      rw [mul_zero]
      exact zero_mem _
    | add v w _ _ hv hw =>
      intro a
      rw [map_add]
      show locMap d T i (algebraMap B (T i) d ^ K) *
        ((ψ v : Fin r → TInvD d T i) a + (ψ w : Fin r → TInvD d T i) a) ∈ _
      rw [mul_add]
      exact add_mem (hv a) (hw a)
    | smul t v _ hv =>
      intro a
      rw [map_smul]
      show locMap d T i (algebraMap B (T i) d ^ K) *
        (locMap d T i t * (ψ v : Fin r → TInvD d T i) a) ∈ _
      rw [mul_left_comm]
      exact mul_mem (RingHom.mem_range_self _ _) (hv a)
  refine ⟨K, fun N hN x a => ?_⟩
  have hx : ((x : etRes X.obj) : X.obj.et) ∈ intersectionSet d T X.obj := x.2
  obtain ⟨v, hv⟩ := hx i
  have e1 : etMap d T i (toLoc d (d ^ N) * j (inclusion X.obj x) a) =
      locMap d T i (algebraMap B (T i) d ^ (N - K)) *
        (locMap d T i (algebraMap B (T i) d ^ K) * (ψ v : Fin r → TInvD d T i) a) := by
    rw [← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hN, hψ x v hv a, map_mul,
      ← map_pow]
    congr 1
    exact RingHom.congr_fun (etMap_comp_algebraMap d T i) (d ^ N)
  rw [e1]
  exact RingHom.mem_range.mp (mul_mem (RingHom.mem_range_self _ _) (hall v a))

theorem coordinate_bound [Finite ι] (X : Tuple d T) {r : ℕ}
    (j : X.obj.et →ₗ[Localization.Away d] (Fin r → Localization.Away d)) :
    ∃ N : ℕ, ∀ x : M X.obj, ∀ a i,
      etMap d T i (toLoc d (d ^ N) * j (inclusion X.obj x) a) ∈ Set.range (locMap d T i) := by
  choose K hK using coordinate_bound_at X j
  obtain ⟨N, hN⟩ := (Set.finite_range K).bddAbove
  exact ⟨N, fun x a i => hK i N (hN ⟨i, rfl⟩) x a⟩

theorem embeds_finite_free (h : Core d T) (X : Tuple d T) :
    ∃ r : ℕ, ∃ f : M X.obj →ₗ[B] (Fin r → B), Function.Injective f := by
  have := h.finiteIndex
  have : Module.Finite (Localization.Away d) X.obj.et := X.property.1.1
  have : Module.Projective (Localization.Away d) X.obj.et := X.property.1.2
  obtain ⟨r, -, j, -, hj, -⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective (Localization.Away d) X.obj.et
  obtain ⟨N, hN⟩ := coordinate_bound X j
  have hinj : Function.Injective (toLoc d) := toLoc_injective h.regular
  have hu : IsUnit (toLoc d (d ^ N)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d).pow N
  have hex : ∀ (x : M X.obj) (a : Fin r),
      ∃ b : B, toLoc d b = toLoc d (d ^ N) * j (inclusion X.obj x) a :=
    fun x a => h.scalarIntersection _ (fun i => hN x a i)
  choose g hg using hex
  refine ⟨r, { toFun := g, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    funext a
    apply hinj
    rw [Pi.add_apply, map_add, hg, hg, hg, ← mul_add]
    congr 1
    exact congrFun (map_add j (inclusion X.obj x) (inclusion X.obj y)) a
  · intro c x
    funext a
    apply hinj
    rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, hg, hg]
    have hc : j (inclusion X.obj (c • x)) = toLoc d c • j (inclusion X.obj x) := by
      rw [map_smul]
      exact map_smul j (toLoc d c) _
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  · intro x y hxy
    have h1 : ∀ a, toLoc d (d ^ N) * j (inclusion X.obj x) a =
        toLoc d (d ^ N) * j (inclusion X.obj y) a := fun a => by
      rw [← hg, ← hg]
      exact congrArg (toLoc d) (congrFun hxy a)
    have h2 : j (inclusion X.obj x) = j (inclusion X.obj y) :=
      funext fun a => hu.mul_left_cancel (h1 a)
    exact Subtype.ext (hj h2)

theorem finite_intersection (h : Core d T) (X : Tuple d T) : Module.Finite B (M X.obj) := by
  have := h.noetherian
  obtain ⟨r, f, hf⟩ := embeds_finite_free h X
  exact Module.Finite.of_injective f hf

def integral (X : WeakTuple d T) (i : ι) : Submodule (T i) (ambient X i) :=
  LinearMap.range (toInvert (algebraMap B (T i) d) (X.loc i)).hom

abbrev defect (X : WeakTuple d T) (i : ι) :=
  ModuleCat.of (T i) (ambient X i ⧸ integral X i)

theorem defect_torsion (X : WeakTuple d T) (i : ι) (x : defect X i) :
    ∃ k : ℕ, (algebraMap B (T i) d) ^ k • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨k, n, hn⟩ := exists_pow_smul_eq (algebraMap B (T i) d) (X.loc i) y
  refine ⟨k, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨n, hn.symm⟩

def toDefect (X : WeakTuple d T) (i : ι) : ambient X i ⟶ defect X i :=
  ModuleCat.ofHom (X := ambient X i) (Y := defect X i) (integral X i).mkQ

def defectArrow (X : WeakTuple d T) (i : ι) :
    etRes X ⟶ (res (algebraMap B (T i))).obj (defect X i) :=
  overlapMap X i ≫ (res (algebraMap B (T i))).map (toDefect X i)

theorem kernel_intersection (X : WeakTuple d T) :
    lattice X = ⨅ i, LinearMap.ker (defectArrow X i).hom := by
  ext x
  rw [Submodule.mem_iInf]
  refine forall_congr' fun i => ?_
  rw [LinearMap.mem_ker]
  have key : ∀ y : ambient X i,
      (Submodule.Quotient.mk y : ambient X i ⧸ integral X i) = 0 ↔ y ∈ integral X i :=
    fun y => Submodule.Quotient.mk_eq_zero _
  refine Iff.trans ?_ (key ((overlapMap X i).hom x)).symm
  refine Iff.trans ?_ LinearMap.mem_range.symm
  exact exists_congr fun v => eq_comm

theorem etEval_isIso [Finite ι] (X : WeakTuple d T) : IsIso (etEval X) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hev : ∀ m : M X, etEval X (toInvert d (M X) m) = inclusion X m := fun m =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (etEval_unit X)) m
  have hu : ∀ k : ℕ, IsUnit (toLoc d (d ^ k)) := fun k => by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d).pow k
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨k, m, hm⟩ := exists_pow_smul_eq d (M X) z
    have h1 : inclusion X m = 0 := by
      rw [← hev, ← hm, map_smul, hz, smul_zero]
      rfl
    have h2 : m = 0 := Subtype.ext h1
    rw [h2, map_zero] at hm
    exact ((hu k).smul_eq_zero).mp hm
  · rintro (e : etRes X)
    choose k hk using fun i => defect_torsion X i ((defectArrow X i).hom e)
    obtain ⟨N, hN⟩ := (Set.finite_range k).bddAbove
    have hmem : d ^ N • e ∈ lattice X := by
      rw [kernel_intersection X, Submodule.mem_iInf]
      intro i
      have key : ∀ (y : defect X i) (n k : ℕ), k ≤ n → algebraMap B (T i) d ^ k • y = 0 →
          algebraMap B (T i) (d ^ n) • y = 0 := by
        intro y n k hkn hy
        rw [map_pow, ← Nat.sub_add_cancel hkn, pow_add, mul_smul, hy, smul_zero]
      rw [LinearMap.mem_ker, map_smul]
      exact key ((defectArrow X i).hom e) N (k i) (hN ⟨i, rfl⟩) (hk i)
    obtain ⟨c, hc⟩ := hu N
    have fin : ∀ e' : X.et, ((c⁻¹ : (Localization.Away d)ˣ) : Localization.Away d) •
        (toLoc d (d ^ N) • e') = e' := fun e' => by
      rw [← hc, smul_smul, Units.inv_mul, one_smul]
    obtain ⟨y, hy⟩ : ∃ y : (invert d).obj (M X), y = toInvert d (M X) ⟨_, hmem⟩ := ⟨_, rfl⟩
    refine ⟨((c⁻¹ : (Localization.Away d)ˣ) : Localization.Away d) • y, ?_⟩
    rw [map_smul, hy, hev]
    exact fin e

theorem regular_intersection (X : WeakTuple d T) : IsSMulRegular (M X) d := by
  intro x y hxy
  apply Subtype.ext
  have h : toLoc d d • ((x : etRes X) : X.et) = toLoc d d • ((y : etRes X) : X.et) :=
    congrArg Subtype.val hxy
  exact ((IsLocalization.Away.algebraMap_isUnit d).smul_left_cancel).mp h

/-- The unit `V → C ⊗ V` is injective for a flat `V` along an injective ring map. -/
private lemma unit_injective_of_flat {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (V : ModuleCat.{u} R) [Module.Flat R V] :
    Function.Injective (unitMap f V).hom := by
  let g : R →ₗ[R] (res f).obj (ModuleCat.of S S) :=
    { toFun := fun r => (f r : S)
      map_add' := f.map_add
      map_smul' := fun r x => by
        change f (r * x) = f r * f x
        exact f.map_mul r x }
  have hg : Function.Injective g := hf
  have key : ∀ v : V, (unitMap f V).hom v = (g.rTensor V) ((TensorProduct.lid R V).symm v) := by
    intro v
    rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul]
    have h1 : g 1 = (1 : S) := f.map_one
    rw [h1]
    rfl
  intro a b hab
  rw [key, key] at hab
  exact (TensorProduct.lid R V).symm.injective
    (Module.Flat.rTensor_preserves_injective_linearMap g hg hab)

theorem locUnit_injective (h : Core d T) (X : Tuple d T) (i : ι) :
    Function.Injective (toInvert (algebraMap B (T i) d) (X.obj.loc i)).hom := by
  have : Module.Projective (T i) (X.obj.loc i) := (X.property.2 i).2
  refine unit_injective_of_flat _ ?_ (X.obj.loc i)
  refine IsLocalization.injective (M := Submonoid.powers (algebraMap B (T i) d))
    (Localization.Away (algebraMap B (T i) d)) ?_
  refine Submonoid.powers_le.mpr ?_
  have key : ∀ x : T i, algebraMap B (T i) d * x = 0 → x = 0 := fun x hx =>
    (h.regularFactor i) (by
      change algebraMap B (T i) d • x = algebraMap B (T i) d • 0
      rw [smul_eq_mul, hx, smul_zero])
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

theorem exists_locValue (h : Core d T) (X : Tuple d T) (i : ι) :
    ∃ f : M X.obj ⟶ (res (algebraMap B (T i))).obj (X.obj.loc i), ∀ x,
      toInvert (algebraMap B (T i) d) (X.obj.loc i) (f x) =
        inOverlap X.obj i (inclusion X.obj x) := by
  let g := (res (algebraMap B (T i))).map (toInvert (algebraMap B (T i) d) (X.obj.loc i))
  have hg : Function.Injective g.hom := locUnit_injective h X i
  let φ := (inclusion X.obj ≫ overlapMap X.obj i).hom
  have hrange : ∀ x, φ x ∈ LinearMap.range g.hom := fun x => by
    obtain ⟨v, hv⟩ := x.2 i
    exact ⟨v, hv.symm⟩
  let e := LinearEquiv.ofInjective g.hom hg
  refine ⟨ModuleCat.ofHom (X := M X.obj) (Y := (res (algebraMap B (T i))).obj (X.obj.loc i))
    (e.symm.toLinearMap.comp (φ.codRestrict _ hrange)), fun x => ?_⟩
  have h1 : g.hom (e.symm ⟨φ x, hrange x⟩) = φ x := by
    have := LinearEquiv.ofInjective_apply g.hom (h := hg) (e.symm ⟨φ x, hrange x⟩)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  exact h1

def locValue (h : Core d T) (X : Tuple d T) (i : ι) := (exists_locValue h X i).choose

theorem locValue_spec (h : Core d T) (X : Tuple d T) (i : ι) (x : M X.obj) :
    toInvert (algebraMap B (T i) d) (X.obj.loc i) (locValue h X i x) =
      inOverlap X.obj i (inclusion X.obj x) :=
  (exists_locValue h X i).choose_spec x

def locEval (h : Core d T) (X : Tuple d T) (i : ι) :
    (extSc (algebraMap B (T i))).obj (M X.obj) ⟶ X.obj.loc i :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap B (T i))).homEquiv _ _).symm (locValue h X i)

theorem offDiagonal (c : Charts d T) {i j : ι} (hne : i ≠ j) :
    ∃ s : (c.point i : Ideal B).primeCompl, ∃ k : ℕ,
      algebraMap B (T j) d ∣ (algebraMap B (T j) (s : B)) ^ k := by
  have hP := (c.point i).2
  have hQ := (c.point j).2
  have hnot : ¬ (c.point j : Ideal B) ≤ (c.point i : Ideal B) := by
    intro hle
    have heq : (c.point i : Ideal B) = (c.point j : Ideal B) := le_antisymm (hP.2 hQ.1 hle) hle
    exact hne (c.point.injective (Subtype.ext heq))
  obtain ⟨s, hsQ, hsP⟩ := Set.not_subset.mp hnot
  have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
    (Stalk (c.point j)) (c.point j : Ideal B) (Ideal.span {d}) hQ
  have hmem : algebraMap B (Stalk (c.point j)) s ∈
      ((Ideal.span {d}).map (algebraMap B (Stalk (c.point j)))).radical := by
    rw [hrad]
    exact Ideal.mem_map_of_mem _ hsQ
  obtain ⟨k, hk⟩ := hmem
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hk
  refine ⟨⟨s, hsP⟩, k, ?_⟩
  have h2 := map_dvd (c.toFactor j) hk
  rw [map_pow] at h2
  have hb : ∀ b : B, c.toFactor j (algebraMap B (Stalk (c.point j)) b) = algebraMap B (T j) b :=
    fun b => RingHom.congr_fun (c.overBase j) b
  rw [hb, hb] at h2
  exact h2

theorem defect_vanishes (c : Charts d T) (X : WeakTuple d T) {i j : ι} (hne : i ≠ j) :
    Subsingleton ((extSc (algebraMap B (Stalk (c.point i)))).obj
      ((res (algebraMap B (T j))).obj (defect X j))) := by
  obtain ⟨s, k, hk⟩ := offDiagonal c hne
  obtain ⟨t, ht⟩ := hk
  suffices H : ∀ z : (extSc (algebraMap B (Stalk (c.point i)))).obj
      ((res (algebraMap B (T j))).obj (defect X j)), z = 0 from
    ⟨fun a b => by rw [H a, H b]⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r q =>
    obtain ⟨m, hm⟩ := defect_torsion X j q
    have hq : ((s : B) ^ (k * m)) • (q : (res (algebraMap B (T j))).obj (defect X j)) = 0 := by
      change algebraMap B (T j) ((s : B) ^ (k * m)) • (q : defect X j) = 0
      have hm' : (algebraMap B (T j) d) ^ m • (q : defect X j) = 0 := hm
      rw [map_pow, pow_mul, ht, mul_pow, mul_comm, mul_smul, hm', smul_zero]
    have hu : IsUnit (algebraMap B (Stalk (c.point i)) ((s : B) ^ (k * m))) :=
      IsLocalization.map_units (Stalk (c.point i))
        (⟨(s : B) ^ (k * m), pow_mem s.2 _⟩ : (c.point i : Ideal B).primeCompl)
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    let r' : Stalk (c.point i) := r
    let w : (res (algebraMap B (Stalk (c.point i)))).obj (ModuleCat.of _ (Stalk (c.point i))) :=
      r' * v
    have hr : r = ((s : B) ^ (k * m)) • w := by
      change r' = algebraMap B (Stalk (c.point i)) ((s : B) ^ (k * m)) * (r' * v)
      rw [mul_comm r' v, ← mul_assoc, mul_comm _ v, hv, one_mul]
    change r ⊗ₜ[B] q = 0
    rw [hr, TensorProduct.smul_tmul, hq, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy]; exact add_zero _

abbrev stalkEt (c : Charts d T) (X : WeakTuple d T) (i : ι) :=
  (extSc (algebraMap B (Stalk (c.point i)))).obj (etRes X)

theorem exists_stalkMap (c : Charts d T) (X : WeakTuple d T) (i : ι) :
    ∃ f : stalkEt c X i ⟶ (res (c.toFactor i)).obj (ambient X i), ∀ x : etRes X,
      f (unitMap (algebraMap B (Stalk (c.point i))) (etRes X) x) = inOverlap X i x := by
  let g : etRes X ⟶ (res (algebraMap B (Stalk (c.point i)))).obj
      ((res (c.toFactor i)).obj (ambient X i)) :=
    overlapMap X i ≫ (ModuleCat.restrictScalarsComp'App (algebraMap B _) (c.toFactor i)
      (algebraMap B (T i)) (c.overBase i).symm _).hom
  refine ⟨((ModuleCat.extendRestrictScalarsAdj _).homEquiv _ _).symm g, fun x => ?_⟩
  have := congrArg (fun φ => φ.hom x)
    (((ModuleCat.extendRestrictScalarsAdj (algebraMap B (Stalk (c.point i)))).homEquiv _ _).apply_symm_apply g)
  exact this

def stalkMap (c : Charts d T) (X : WeakTuple d T) (i : ι) := (exists_stalkMap c X i).choose

/-- Keep the unit tensor in the module over the extended coefficient ring. -/
private def unitTensor {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ModuleCat.{u} R} (x : N) : (extSc f).obj N := unitMap f N x

open scoped TensorProduct in
private lemma exists_tensorEquiv {R S : Type u} [CommRing R] [CommRing S] [a : Algebra R S]
    (N : ModuleCat.{u} R) : ∃ e : (extSc (algebraMap R S)).obj N ≃ₗ[S] S ⊗[R] N,
      ∀ n : N, e (unitTensor (algebraMap R S) n) = 1 ⊗ₜ[R] n := by
  let f := algebraMap R S
  suffices aux : ∀ (b : Algebra R S) (_ : b = f.toAlgebra),
      letI := b
      ∃ e : (extSc f).obj N ≃ₗ[S] S ⊗[R] N,
        ∀ n : N, e (unitTensor f n) = 1 ⊗ₜ[R] n from
    aux a toAlgebra_algebraMap.symm
  intro b hb
  subst b
  exact ⟨LinearEquiv.refl _ _, fun _ => rfl⟩

/-- Tensor associativity for the specified composite, with its value on unit tensors. -/
private lemma exists_compIso {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
    (f : R →+* A) (g : A →+* C) (h : R →+* C) (eqn : g.comp f = h) (N : ModuleCat.{u} R) :
    ∃ e : (extSc h).obj N ≅ (extSc g).obj ((extSc f).obj N),
      ∀ n : N, e.hom (unitTensor h n) = unitTensor g (unitTensor f n) := by
  subst h
  exact ⟨(ModuleCat.extendScalarsComp f g).app N,
    ModuleCat.extendScalarsComp_hom_app_one_tmul f g N⟩

open scoped TensorProduct in
private lemma exists_localizedTensorIso {R C S D : Type u}
    [CommRing R] [CommRing C] [CommRing S] [CommRing D]
    [Algebra R C] [Algebra R S] [Algebra C D] (P : Submonoid R) [IsLocalization P S]
    [IsLocalization (Algebra.algebraMapSubmonoid C P) D] (g₀ : S →+* D)
    (comm : g₀.comp (algebraMap R S) = (algebraMap C D).comp (algebraMap R C))
    (N : ModuleCat.{u} S) :
    ∃ e : (extSc (algebraMap R C)).obj ((res (algebraMap R S)).obj N) ≅
        (res (algebraMap C D)).obj ((extSc g₀).obj N),
      ∀ x : N, e.hom (unitTensor (N := (res (algebraMap R S)).obj N) _ x) = unitTensor g₀ x := by
  let : Algebra S D := g₀.toAlgebra
  let : Algebra R D := ((algebraMap C D).comp (algebraMap R C)).toAlgebra
  have : IsScalarTower R C D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq' comm.symm
  have : Algebra.IsPushout R C S D := Algebra.isPushout_of_isLocalization P ..
  let : Module R N := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨a, ha⟩ := exists_tensorEquiv (S := C) ((res (algebraMap R S)).obj N)
  obtain ⟨b, hb⟩ := exists_tensorEquiv (S := D) N
  let a' : (extSc (algebraMap R C)).obj ((res (algebraMap R S)).obj N) ≃ₗ[C] C ⊗[R] N := a
  let g := Algebra.IsPushout.cancelBaseChange R C S D N
  let V := ModuleCat.of D (D ⊗[S] N)
  let v : D ⊗[S] N ≃ₗ[C] (res (algebraMap C D)).obj V :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun s z => (IsScalarTower.algebraMap_smul D s z).symm }
  let k : V ≅ (extSc g₀).obj N := b.symm.toModuleIso
  let e := a'.trans (g.symm.trans v)
  refine ⟨e.toModuleIso ≪≫ (res (algebraMap C D)).mapIso k, fun x => ?_⟩
  have h₁ : a' (unitTensor _ x) = (1 : C) ⊗ₜ[R] x := ha x
  have h₂ : g.symm ((1 : C) ⊗ₜ[R] x) = (1 : D) ⊗ₜ[S] x :=
    (Algebra.IsPushout.cancelBaseChange_symm_tmul R C S D N 1 x).trans
      (congrArg (fun t : D => t ⊗ₜ[S] x) (map_one _))
  exact (congrArg (fun z => b.symm (g.symm z)) h₁).trans
    ((congrArg b.symm h₂).trans (b.symm_apply_eq.mpr (hb x).symm))

theorem stalkMap_baseChange (c : Charts d T) (X : WeakTuple d T) (i : ι) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj (c.toFactor i)).homEquiv _ _).symm
      (stalkMap c X i)) := by
  obtain ⟨a, ha⟩ := exists_compIso _ _ _ (c.overBase i) (etRes X)
  obtain ⟨p, hp⟩ := exists_localizedTensorIso (C := T i) (Submonoid.powers d)
    (etMap d T i) (etMap_comp_algebraMap d T i) X.et
  let b := p ≪≫ (res (locMap d T i)).mapIso (X.glue i)
  have hb (x : etRes X) : b.hom (unitTensor _ x) = inOverlap X i x :=
    congrArg (fun z => (X.glue i).hom z) (hp x)
  let e := a.symm ≪≫ b
  let g := ((ModuleCat.extendRestrictScalarsAdj (c.toFactor i)).homEquiv _ _).symm
    (stalkMap c X i)
  suffices hg : g = e.hom by change IsIso g; rw [hg]; infer_instance
  apply ((ModuleCat.extendRestrictScalarsAdj (c.toFactor i)).homEquiv _ _).injective
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  have hg : g (unitTensor (c.toFactor i) (unitTensor _ x)) = inOverlap X i x :=
    (ConcreteCategory.congr_hom
      (((ModuleCat.extendRestrictScalarsAdj (c.toFactor i)).homEquiv _ _).apply_symm_apply
        (stalkMap c X i)) _).trans ((exists_stalkMap c X i).choose_spec x)
  change g (unitTensor _ (unitTensor _ x)) = b.hom (a.inv (unitTensor _ (unitTensor _ x)))
  rw [hg, ← ha, show a.inv (a.hom (unitTensor _ x)) = unitTensor _ x from
    ConcreteCategory.congr_hom a.hom_inv_id _, hb]

private lemma stalk_clear (q : Point d) (N : ModuleCat.{u} B)
    (z : (extSc (algebraMap B (Stalk q))).obj N) :
    ∃ s : (q : Ideal B).primeCompl, ∃ n : N,
      algebraMap B (Stalk q) (s : B) • z = unitTensor _ n := by
  obtain ⟨e, he⟩ := exists_tensorEquiv (S := Stalk q) N
  obtain ⟨⟨n, s⟩, hs⟩ := IsLocalizedModule.surj (q : Ideal B).primeCompl
    (TensorProduct.mk B (Stalk q) N 1) (e z)
  refine ⟨s, n, e.injective ?_⟩
  rw [map_smul, he, algebraMap_smul]
  exact hs

theorem localized_intersection [Finite ι] (c : Charts d T) (X : WeakTuple d T) (i : ι)
    (y : stalkEt c X i) :
    y ∈ Set.range (((extSc (algebraMap B (Stalk (c.point i)))).map (inclusion X)).hom) ↔
      stalkMap c X i y ∈ integral X i := by
  classical
  let R := Stalk (c.point i)
  let f := algebraMap B R
  let incl := (extSc f).map (inclusion X)
  let F : stalkEt c X i → ambient X i := fun z => stalkMap c X i z
  have hF : ∀ e : etRes X, F (unitTensor f e) = inOverlap X i e :=
    (exists_stalkMap c X i).choose_spec
  have hsm : ∀ (r : R) (z : stalkEt c X i), F (r • z) = c.toFactor i r • F z :=
    fun r z => (stalkMap c X i).hom.map_smul r z
  let θ : ∀ j, etRes X → ambient X j := fun j e => (overlapMap X j).hom e
  have hθ : ∀ j (b : B) (e : etRes X), θ j (b • e) = algebraMap B (T j) b • θ j e :=
    fun j b e => (overlapMap X j).hom.map_smul b e
  have hun : ∀ (b : B) (e : etRes X), unitTensor f (b • e) = f b • unitTensor f e :=
    fun b e => (unitMap f (etRes X)).hom.map_smul b e
  have hlat : ∀ e : etRes X, (∀ j, θ j e ∈ integral X j) → e ∈ lattice X := by
    intro e he j
    obtain ⟨v, hv⟩ := he j
    exact ⟨v, hv.symm⟩
  have hincl : ∀ m : M X, incl.hom (unitTensor f m) = unitTensor f (inclusion X m) :=
    fun _ => rfl
  change y ∈ Set.range incl.hom ↔ F y ∈ integral X i
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨s, m, hm⟩ := stalk_clear (c.point i) (M X) z
    obtain ⟨v, hv⟩ := (IsLocalization.map_units R s).exists_left_inv
    have hz : z = v • unitTensor f m := by
      rw [← hm, ← mul_smul, hv, one_smul]
    rw [hz, map_smul, hincl, hsm, hF]
    obtain ⟨w, hw⟩ := m.2 i
    exact Submodule.smul_mem _ _ ⟨w, hw.symm⟩
  · intro hy
    obtain ⟨s, e, he⟩ := stalk_clear (c.point i) (etRes X) y
    have h2 : θ i e ∈ integral X i := by
      have : θ i e = F (unitTensor f e) := (hF e).symm
      rw [this, ← he, hsm]
      exact Submodule.smul_mem _ _ hy
    have clear_each : ∀ j, ∃ n ∈ (c.point i : Ideal B).primeCompl,
        algebraMap B (T j) n • θ j e ∈ integral X j := by
      intro j
      by_cases hij : i = j
      · subst hij
        exact ⟨1, one_mem _, by rw [map_one, one_smul]; exact h2⟩
      · obtain ⟨t, k, w, hw⟩ := offDiagonal c hij
        obtain ⟨m, hm⟩ := defect_torsion X j ((toDefect X j).hom (θ j e))
        refine ⟨(t : B) ^ (k * m), pow_mem t.2 _, ?_⟩
        rw [map_pow, pow_mul, hw, mul_pow, mul_comm, mul_smul]
        apply Submodule.smul_mem
        have h0 : (toDefect X j).hom ((algebraMap B (T j) d) ^ m • θ j e) = 0 := by
          rw [map_smul]; exact hm
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
    choose n hn hnmem using clear_each
    have := Fintype.ofFinite ι
    let t : B := ∏ j, n j
    have ht : t ∈ (c.point i : Ideal B).primeCompl := Submonoid.prod_mem _ fun j _ => hn j
    have hmem : t • e ∈ lattice X := by
      refine hlat _ fun j => ?_
      dsimp only [t]
      rw [hθ, ← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ j), map_mul, mul_comm,
        mul_smul]
      exact Submodule.smul_mem _ _ (hnmem j)
    have hu : IsUnit (algebraMap B R (t * s)) :=
      IsLocalization.map_units R (⟨t * s, mul_mem ht s.2⟩ : (c.point i : Ideal B).primeCompl)
    obtain ⟨u, hu'⟩ := hu.exists_left_inv
    let m : M X := ⟨t • e, hmem⟩
    have hfin : incl.hom (unitTensor f m) = f (t * s) • y := by
      rw [hincl]
      change unitTensor f (t • e) = _
      rw [hun, ← he, ← mul_smul, ← map_mul]
    refine ⟨u • unitTensor f m, ?_⟩
    rw [map_smul, hfin, ← mul_smul, hu', one_smul]

section Descent
variable {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C) (r : R)

-- The *canonical* map on a bounded R-module. No finiteness of V.
/-- Every scalar of `C` is congruent modulo `f(r)ᵏ` to the image of a scalar of `R`. -/
private lemma exists_lift_mod (k : ℕ) (hk : Function.Surjective (principalQuotMap f (r ^ k)))
    (c : C) : ∃ a : R, ∃ t : C, c = f a + (f r) ^ k * t := by
  obtain ⟨q, hq⟩ := hk (Ideal.Quotient.mk _ c)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h : Ideal.Quotient.mk (Ideal.span {f (r ^ k)}) (f a) = Ideal.Quotient.mk _ c := hq
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨a, -t, ?_⟩
  rw [map_pow] at ht
  linear_combination ht

-- The *canonical* map on a bounded R-module. No finiteness of V.

theorem unit_bijective_of_annihilated (k : ℕ) (hf : Function.Bijective (principalQuotMap f (r ^ k)))
    (V : ModuleCat.{u} R) (hv : ∀ v : V, r ^ k • v = 0) :
    Function.Bijective (unitMap f V).hom := by
  classical
  -- `V` is a module over `R ⧸ (rᵏ)`, and `C` maps to `R ⧸ (rᵏ)` through `C ⧸ (f rᵏ)`.
  have hI : Module.IsTorsionBySet R V ((Ideal.span {r ^ k} : Ideal R) : Set R) :=
    (Module.isTorsionBySet_span_singleton_iff (r ^ k)).mpr fun v => hv v
  let _ : Module (R ⧸ Ideal.span {r ^ k}) V := hI.module
  let e : R ⧸ Ideal.span {r ^ k} ≃+* C ⧸ Ideal.span {f (r ^ k)} := RingEquiv.ofBijective _ hf
  let g : C →+* R ⧸ Ideal.span {r ^ k} := e.symm.toRingHom.comp (Ideal.Quotient.mk _)
  have hg : ∀ a : R, g (f a) = Ideal.Quotient.mk _ a := by
    intro a
    apply e.injective
    change e (e.symm _) = principalQuotMap f (r ^ k) (Ideal.Quotient.mk _ a)
    rw [RingEquiv.apply_symm_apply]
    rfl
  let S' := (ModuleCat.restrictScalars f).obj (ModuleCat.of C C)
  let toC : S' → C := fun c => c
  let ofC : C → S' := fun c => c
  -- the inverse `c ⊗ v ↦ g(c) • v`
  let φ : S' →ₗ[R] V →ₗ[R] V :=
    LinearMap.mk₂ R (fun (c : S') (v : V) => g c • v)
      (fun c₁ c₂ v => by
        rw [← add_smul]
        congr 1
        exact map_add g c₁ c₂)
      (fun a c v => by
        have h : g (a • c) = Ideal.Quotient.mk _ a * g c := by
          change g (f a * toC c) = _
          rw [map_mul, hg]
        rw [h, mul_smul]
        rfl)
      (fun c v₁ v₂ => smul_add _ _ _)
      (fun a c v => by
        change g c • (Ideal.Quotient.mk (Ideal.span {r ^ k}) a • v) =
          Ideal.Quotient.mk (Ideal.span {r ^ k}) a • (g c • v)
        rw [smul_smul, smul_smul, mul_comm])
  let ψ : TensorProduct R S' V →ₗ[R] V := TensorProduct.lift φ
  have hleft : ∀ v : V, ψ ((unitMap f V).hom v) = v := fun v => by
    change g 1 • v = v
    rw [map_one, one_smul]
  have hsurj : ∀ z : TensorProduct R S' V, ∃ v : V, (unitMap f V).hom v = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      obtain ⟨a, t, hc⟩ := exists_lift_mod f r k hf.2 c
      have hc' : c = a • ofC 1 + r ^ k • ofC t := by
        change toC c = f a * 1 + f (r ^ k) * t
        rw [mul_one, map_pow]
        exact hc
      refine ⟨a • v, ?_⟩
      change ofC 1 ⊗ₜ[R] (a • v) = c ⊗ₜ[R] v
      rw [hc', TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul, hv,
        TensorProduct.tmul_zero, add_zero]
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨v₁, rfl⟩ := h₁
      obtain ⟨v₂, rfl⟩ := h₂
      exact ⟨v₁ + v₂, map_add _ _ _⟩
  exact ⟨Function.LeftInverse.injective hleft, fun z => hsurj z⟩

variable {E : ModuleCat.{u} R} {V : ModuleCat.{u} C}

def extendedSpan (j : E ⟶ (res f).obj V) (U : Submodule R E) : Submodule C V :=
  Submodule.span C ((fun x : E => (j x : V)) '' (U : Set E))

private lemma hom_smul (j : E ⟶ (res f).obj V) (a : R) (x : E) :
    (j (a • x) : V) = f a • (j x : V) :=
  j.hom.map_smul a x

theorem descend_interval (hf : f.FaithfullyFlat) (k : ℕ)
    (hk : Function.Bijective (principalQuotMap f (r ^ k)))
    (j : E ⟶ (res f).obj V)
    (hj : IsIso (((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm j))
    (U : Submodule R E) (L : Submodule C V) (upper : L ≤ extendedSpan f j U)
    (lower : ∀ x ∈ U, (f r) ^ k • (j x : V) ∈ L) :
    ∃ W : Submodule R E, (∀ x : E, x ∈ W ↔ (j x : V) ∈ L) ∧ extendedSpan f j W = L := by
  -- Only surjectivity of `R → C ⧸ (f r)ᵏ` is used (`hf`, `hj` are not needed):
  -- the descended `W` is the inverse image of `L`.
  let g : E → V := fun x => j x
  have g_smul : ∀ (a : R) (x : E), g (a • x) = f a • g x := hom_smul f j
  have g_add : ∀ x y : E, g (x + y) = g x + g y := fun x y => j.hom.map_add x y
  have g_zero : g 0 = 0 := j.hom.map_zero
  have hspan : ∀ U' : Submodule R E, extendedSpan f j U' = Submodule.span C (g '' U') :=
    fun _ => rfl
  have lower' : ∀ x ∈ U, (f r) ^ k • g x ∈ L := lower
  rw [hspan] at upper
  let W : Submodule R E :=
    { carrier := {x | g x ∈ L}
      add_mem' := fun {x y} hx hy => by
        change g (x + y) ∈ L
        rw [g_add]
        exact L.add_mem hx hy
      zero_mem' := by
        change g 0 ∈ L
        rw [g_zero]
        exact L.zero_mem
      smul_mem' := fun a x hx => by
        change g (a • x) ∈ L
        rw [g_smul]
        exact L.smul_mem _ hx }
  refine ⟨W, fun x => Iff.rfl, ?_⟩
  rw [hspan]
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  · -- every element of the span of `j U` is `j u` plus `f(r)ᵏ` times an element of that span
    have key : ∀ y ∈ Submodule.span C (g '' U), ∃ u ∈ U, ∃ z ∈ Submodule.span C (g '' U),
        y = g u + (f r) ^ k • z := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hx, 0, Submodule.zero_mem _, by rw [smul_zero, add_zero]⟩
      | zero =>
        exact ⟨0, U.zero_mem, 0, Submodule.zero_mem _, by rw [g_zero, smul_zero, add_zero]⟩
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨u₁, hu₁, z₁, hz₁, rfl⟩ := h₁
        obtain ⟨u₂, hu₂, z₂, hz₂, rfl⟩ := h₂
        refine ⟨u₁ + u₂, U.add_mem hu₁ hu₂, z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, ?_⟩
        rw [g_add, smul_add]
        abel
      | smul c y _ h =>
        obtain ⟨u, hu, z, hz, rfl⟩ := h
        obtain ⟨a, t, hc⟩ := exists_lift_mod f r k hk.2 c
        refine ⟨a • u, U.smul_mem a hu, t • g u + c • z,
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩))
            (Submodule.smul_mem _ _ hz), ?_⟩
        rw [g_smul]
        subst hc
        module
    have mulL : ∀ z ∈ Submodule.span C (g '' U), (f r) ^ k • z ∈ L := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        exact lower' x hx
      | zero => rw [smul_zero]; exact L.zero_mem
      | add y₁ y₂ _ _ h₁ h₂ => rw [smul_add]; exact L.add_mem h₁ h₂
      | smul c y _ h => rw [smul_comm]; exact L.smul_mem c h
    have mulW : ∀ z ∈ Submodule.span C (g '' U),
        (f r) ^ k • z ∈ Submodule.span C (g '' (W : Set E)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        refine Submodule.subset_span ⟨r ^ k • x, ?_, ?_⟩
        · change g (r ^ k • x) ∈ L
          rw [g_smul, map_pow]
          exact lower' x hx
        · rw [g_smul, map_pow]
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ h₁ h₂ => rw [smul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c y _ h => rw [smul_comm]; exact Submodule.smul_mem _ c h
    intro y hy
    obtain ⟨u, -, z, hz, rfl⟩ := key y (upper hy)
    have huW : u ∈ W := by
      change g u ∈ L
      have h := L.sub_mem hy (mulL z hz)
      rwa [add_sub_cancel_right] at h
    exact Submodule.add_mem _ (Submodule.subset_span ⟨u, huW, rfl⟩) (mulW z hz)

end Descent

-- U here is V1's *upper* lattice d^(-k) U₀. The exponent across the interval is 2k.
theorem lattice_sandwich (c : Charts d T) (X : Tuple d T) (i : ι) :
    ∃ U : Submodule (Stalk (c.point i)) (stalkEt c X.obj i), U.FG ∧ ∃ k : ℕ,
      0 < k ∧ integral X.obj i ≤ extendedSpan (c.toFactor i) (stalkMap c X.obj i) U ∧
      ∀ x ∈ U, (algebraMap B (T i) d) ^ (2*k) •
        (stalkMap c X.obj i x : ambient X.obj i) ∈ integral X.obj i := by
  classical
  let σ : stalkEt c X.obj i → ambient X.obj i := fun x => stalkMap c X.obj i x
  have σ_smul : ∀ (p : Stalk (c.point i)) (x : stalkEt c X.obj i),
      σ (p • x) = c.toFactor i p • σ x := fun p x => (stalkMap c X.obj i).hom.map_smul p x
  have σ_add : ∀ x y : stalkEt c X.obj i, σ (x + y) = σ x + σ y :=
    fun x y => (stalkMap c X.obj i).hom.map_add x y
  have σ_zero : σ 0 = 0 := (stalkMap c X.obj i).hom.map_zero
  have hspan : ∀ U' : Submodule (Stalk (c.point i)) (stalkEt c X.obj i),
      extendedSpan (c.toFactor i) (stalkMap c X.obj i) U' = Submodule.span (T i) (σ '' U') :=
    fun _ => rfl
  -- every element of the ambient module is a finite `T i`-combination of values of `σ`
  let Φ := ((ModuleCat.extendRestrictScalarsAdj (c.toFactor i)).homEquiv _ _).symm
    (stalkMap c X.obj i)
  have hΦ : Function.Surjective Φ := by
    have := stalkMap_baseChange c X.obj i
    exact (ConcreteCategory.bijective_of_isIso Φ).2
  let S'' := (ModuleCat.restrictScalars (c.toFactor i)).obj (ModuleCat.of (T i) (T i))
  let toT : S'' → T i := fun t => t
  have hfin' : ∀ z : TensorProduct (Stalk (c.point i)) S'' (stalkEt c X.obj i),
      ∃ s : Finset (stalkEt c X.obj i), Φ z ∈ Submodule.span (T i) (σ '' (s : Set _)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul t x =>
      refine ⟨{x}, ?_⟩
      change toT t • σ x ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, by simp, rfl⟩)
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨s₁, hs₁⟩ := h₁
      obtain ⟨s₂, hs₂⟩ := h₂
      refine ⟨s₁ ∪ s₂, ?_⟩
      have e : Φ (z₁ + z₂) = Φ z₁ + Φ z₂ := map_add Φ.hom z₁ z₂
      rw [e]
      exact Submodule.add_mem _
        (Submodule.span_mono (Set.image_mono (by simp)) hs₁)
        (Submodule.span_mono (Set.image_mono (by simp)) hs₂)
  have hfin : ∀ y : ambient X.obj i, ∃ s : Finset (stalkEt c X.obj i),
      y ∈ Submodule.span (T i) (σ '' (s : Set _)) := by
    intro y
    obtain ⟨z, rfl⟩ := hΦ y
    exact hfin' z
  -- finitely many generators of the lattice `L_i`
  have hfinL : Module.Finite (T i) (X.obj.loc i) := (X.property.2 i).1
  obtain ⟨G, hG⟩ := hfinL.fg_top
  let τ := (toInvert (algebraMap B (T i) d) (X.obj.loc i)).hom
  choose s hs using fun g : X.obj.loc i => hfin (τ g)
  let S : Finset (stalkEt c X.obj i) := G.biUnion s
  -- `d`-power denominators of the values of `σ`
  have htors : ∀ y : ambient X.obj i, ∃ n : ℕ,
      (algebraMap B (T i) d) ^ n • y ∈ integral X.obj i := by
    intro y
    obtain ⟨n, hn⟩ := defect_torsion X.obj i (Submodule.Quotient.mk y)
    refine ⟨n, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hn
  choose n hn using fun x : stalkEt c X.obj i => htors (σ x)
  refine ⟨Submodule.span _ (S : Set _), ⟨S, rfl⟩, S.sup n + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [hspan]
    intro y hy
    obtain ⟨ℓ, rfl⟩ := LinearMap.mem_range.mp hy
    clear hy
    have hℓ : ℓ ∈ Submodule.span (T i) (G : Set (X.obj.loc i)) := hG ▸ Submodule.mem_top
    induction hℓ using Submodule.span_induction with
    | mem g hg =>
      refine Submodule.span_mono (Set.image_mono ?_) (hs g)
      intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g, hg, hx⟩))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add ℓ₁ ℓ₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul t ℓ _ h => rw [map_smul]; exact Submodule.smul_mem _ t h
  · intro x hx
    change (algebraMap B (T i) d) ^ (2 * (S.sup n + 1)) • σ x ∈ integral X.obj i
    induction hx using Submodule.span_induction with
    | mem x hx =>
      have hle : n x ≤ 2 * (S.sup n + 1) := by
        have := Finset.le_sup (f := n) (Finset.mem_coe.mp hx)
        omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
      rw [hm, pow_add, mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ (hn x)
    | zero => rw [σ_zero, smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [σ_add, smul_add]; exact Submodule.add_mem _ hx hy
    | smul p x _ h =>
      rw [σ_smul, smul_comm]
      exact Submodule.smul_mem _ _ h

private lemma flat_map_injective {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.Flat) {N P : ModuleCat.{u} R} (j : N ⟶ P) (hj : Function.Injective j.hom) :
    Function.Injective ((extSc f).map j).hom := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  exact Module.Flat.lTensor_preserves_injective_linearMap j.hom hj (M := S)

private lemma transpose_unit {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ModuleCat.{u} R} {P : ModuleCat.{u} S} (j : N ⟶ (res f).obj P) (n : N) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm j (unitTensor f n) = j n :=
  ConcreteCategory.congr_hom (((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).apply_symm_apply j) n

private lemma locEval_chart (h : Core d T) (c : Charts d T) (hc : ChartFacts c)
    (X : Tuple d T) (i : ι) : IsIso (locEval h X i) := by
  let := h.finiteIndex
  let R := Stalk (c.point i)
  let f := algebraMap B R
  let g := c.toFactor i
  let t := algebraMap B (T i)
  let N := M X.obj
  let L := X.obj.loc i
  let j := (extSc f).map (inclusion X.obj)
  let Φ := ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm (stalkMap c X.obj i)
  let l : L ⟶ ambient X.obj i := toInvert (t d) L
  let α := locEval h X i ≫ l
  obtain ⟨a, ha⟩ := exists_compIso f g t (c.overBase i) N
  -- Check the evaluation square on the global lattice before extending scalars.
  have comm : α = a.hom ≫ (extSc g).map j ≫ Φ := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro n
    change l (locEval h X i (unitTensor t n)) =
      Φ ((extSc g).map j (a.hom (unitTensor t n)))
    rw [ha]
    change l (locEval h X i (unitTensor t n)) =
      Φ (unitTensor g (unitTensor f (inclusion X.obj n)))
    exact ((congrArg (fun v => l v) (transpose_unit t (locValue h X i) n)).trans
      (locValue_spec h X i n)).trans
      (((transpose_unit g (stalkMap c X.obj i) _).trans
        ((exists_stalkMap c X.obj i).choose_spec _)).symm)
  have hj : Function.Injective j.hom :=
    flat_map_injective f (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat R
      (c.point i : Ideal B).primeCompl)) _ (lattice X.obj).injective_subtype
  have hΦ : IsIso Φ := stalkMap_baseChange c X.obj i
  have hα : Function.Injective α.hom := by
    rw [comm]
    exact (ConcreteCategory.bijective_of_isIso Φ).1.comp
      ((flat_map_injective g (hc.faithful i).flat j hj).comp
        (ConcreteCategory.bijective_of_isIso a.hom).1)
  obtain ⟨U, -, k, -, upper, lower⟩ := lattice_sandwich c X i
  have hgd : g (f d) = t d := RingHom.congr_fun (c.overBase i) d
  obtain ⟨W, hW, hspan⟩ := descend_interval g (f d) (hc.faithful i) (2*k)
    (hc.trunc i _) (stalkMap c X.obj i) hΦ U (integral X.obj i) upper (hgd.symm ▸ lower)
  -- The completed image contains the generators of the descended lattice.
  have hle : extendedSpan g (stalkMap c X.obj i) W ≤ LinearMap.range α.hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz⟩ := (localized_intersection c X.obj i y).mpr ((hW y).mp hy)
    refine ⟨a.inv (unitTensor g z), ?_⟩
    rw [comm]
    change Φ ((extSc g).map j (a.hom (a.inv (unitTensor g z)))) = _
    rw [show a.hom (a.inv (unitTensor g z)) = unitTensor g z from
      ConcreteCategory.congr_hom a.inv_hom_id _]
    change Φ (unitTensor g (j.hom z)) = _
    exact (transpose_unit g (stalkMap c X.obj i) (j.hom z)).trans
      (congrArg (fun v => stalkMap c X.obj i v) hz)
  rw [hspan] at hle
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨fun _ _ he => hα (congrArg (fun v => l v) he), fun v => ?_⟩
  obtain ⟨z, hz⟩ := hle (show l v ∈ integral X.obj i from ⟨v, rfl⟩)
  exact ⟨z, locUnit_injective h X i hz⟩

theorem locEval_isIso (h : Core d T) (X : Tuple d T) (i : ι) : IsIso (locEval h X i) := by
  rcases h.charts with hB | ⟨c, hc⟩
  · have := Module.subsingleton B (T i)
    have := Module.subsingleton (T i) ((extSc (algebraMap B (T i))).obj (M X.obj))
    have := Module.subsingleton (T i) (X.obj.loc i)
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · exact locEval_chart h c hc X i

abbrev stalkModule (q : Point d) (N : ModuleCat.{u} B) := LocalizedModule (q : Ideal B).primeCompl N
abbrev stalkIdeal (q : Point d) := Ideal.span {algebraMap B (Stalk q) d}
abbrev freeReduction (q : Point d) (N : ModuleCat.{u} B) :=
  Module.Free (Stalk q ⧸ stalkIdeal q)
    (stalkModule q N ⧸ stalkIdeal q • (⊤ : Submodule (Stalk q) (stalkModule q N)))

theorem generic_free (h : Core d T) (X : Tuple d T) (q : Point d) :
    freeReduction q (M X.obj) := by
  rcases h.charts with hB | ⟨c, hc⟩
  · exact False.elim (q.property.1.1.ne_top (Subsingleton.elim _ _))
  obtain ⟨i, rfl⟩ := c.point.surjective q
  let R := Stalk (c.point i)
  let g := c.toFactor i
  let f := algebraMap B R
  let N := M X.obj
  let V := (extSc f).obj N
  let Z := stalkModule (c.point i) N
  let I := stalkIdeal (c.point i)
  let : Algebra R (T i) := g.toAlgebra
  have : Module.FaithfullyFlat R (T i) := hc.faithful i
  have : IsIso (locEval h X i) := locEval_isIso h X i
  obtain ⟨a, -⟩ := exists_compIso f g _ (c.overBase i) N
  obtain ⟨e, -⟩ := exists_tensorEquiv (S := T i) V
  have hproj : Module.Projective (T i) (X.obj.loc i) := (X.property.2 i).2
  -- Descend flatness of the completed lattice to the ordinary stalk.
  have he : TensorProduct R (T i) V ≃ₗ[T i] X.obj.loc i :=
    e.symm.trans (a.symm ≪≫ asIso (locEval h X i)).toLinearEquiv
  have hL : Module.Flat (T i) (X.obj.loc i) := Module.Flat.of_projective
  have hV : Module.Flat (T i) (TensorProduct R (T i) V) := Module.Flat.of_linearEquiv he
  have : Module.Flat R V := Module.Flat.of_flat_tensorProduct R V (T i)
  obtain ⟨b, -⟩ := exists_tensorEquiv (S := R) N
  let w : Z ≃ₗ[R] V := (LocalizedModule.equivTensorProduct (c.point i : Ideal B).primeCompl N).trans
    b.symm
  have : Module.Flat R Z := Module.Flat.of_linearEquiv w
  have : Module.Finite B N := finite_intersection h X
  have : Module.Finite R Z := inferInstanceAs (Module.Finite (Stalk (c.point i))
    (LocalizedModule (c.point i : Ideal B).primeCompl N))
  have : Module.Free R Z := Module.free_of_flat_of_isLocalRing
  exact Module.Free.of_equiv ((TensorProduct.quotTensorEquivQuotSMul Z I).extendScalarsOfSurjective
    (S := R ⧸ I) Ideal.Quotient.mk_surjective)

theorem reflexive_intersection (h : Core d T) (X : Tuple d T) : IsReflexive d (M X.obj) := by
  let := h.finiteIndex
  let := etEval_isIso X.obj
  obtain ⟨e, -⟩ := exists_tensorEquiv (S := Localization.Away d) (M X.obj)
  let g := (LocalizedModule.equivTensorProduct (Submonoid.powers d) (M X.obj)).trans
    (e.symm.trans (asIso (etEval X.obj)).toLinearEquiv)
  have := X.property.1.1
  have := X.property.1.2
  exact ⟨finite_intersection h X, regular_intersection X.obj,
    Module.Finite.equiv g.symm, Module.Projective.of_equiv' g.symm, generic_free h X⟩

theorem stalk_free_of_reflexive (h : Core d T) (N : ModuleCat.{u} B) (hr : IsReflexive d N)
    (q : Point d) : Module.Free (Stalk q) (stalkModule q N) := by
  let x := algebraMap B (Stalk q) d
  have := h.noetherian
  have : Module.Finite B N := hr.1
  have hx : x ∈ Ring.jacobson (Stalk q) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (q : Ideal B) d).2
    exact q.property.1.2 (Ideal.subset_span (Set.mem_singleton d))
  have hreg : IsSMulRegular (stalkModule q N) x :=
    hr.2.1.of_isLocalizedModule (Stalk q) (q : Ideal B).primeCompl
      (LocalizedModule.mkLinearMap _ N)
  have := Module.finitePresentation_of_finite (Stalk q) (stalkModule q N)
  apply (Module.free_quotSMulTop_iff_free _ _ hx hreg).1
  have : freeReduction q N := hr.2.2.2.2 q
  let e := Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x
    (⊤ : Submodule (Stalk q) (stalkModule q N)))
  exact Module.Free.of_equiv (e.extendScalarsOfSurjective
    (S := Stalk q ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective)

/-- The categorical extension uses the scalar action induced by the chosen ring map. -/
private def tensorExtendEquiv {R C : Type u} [CommRing R] [CommRing C] [a : Algebra R C]
    (N : ModuleCat.{u} R) : TensorProduct R C N ≃ₗ[C] (extSc (algebraMap R C)).obj N := by
  let f := algebraMap R C
  suffices aux : ∀ (b : Algebra R C), b = f.toAlgebra →
      letI := b
      TensorProduct R C N ≃ₗ[C] (extSc f).obj N from aux a toAlgebra_algebraMap.symm
  intro b hb
  subst b
  exact LinearEquiv.refl C ((extSc f).obj N)

private def localizedExtendEquiv (S : Submonoid B) (N : ModuleCat.{u} B) :
    LocalizedModule S N ≃ₗ[Localization S] (extSc (algebraMap B (Localization S))).obj N :=
  (LocalizedModule.equivTensorProduct S N).trans (tensorExtendEquiv N)

theorem tuple_baseChange (h : Core d T) (N : ModuleCat.{u} B) (hr : IsReflexive d N) :
    IsTuple d T ((baseChange d T).obj N) := by
  have : Module.Finite B N := hr.1
  have : Module.Projective (Localization.Away d) (LocalizedModule (Submonoid.powers d) N) :=
    hr.2.2.2.1
  refine ⟨⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · exact Module.Finite.equiv (localizedExtendEquiv (Submonoid.powers d) N)
  · exact Module.Projective.of_equiv' (localizedExtendEquiv (Submonoid.powers d) N)
  · let := (algebraMap B (T i)).toAlgebra
    exact Module.Finite.base_change B (T i) N
  · rcases h.charts with hzero | ⟨c, _⟩
    · have := Algebra.subsingleton B (T i)
      have := Module.Free.of_subsingleton' (T i) (((baseChange d T).obj N).loc i)
      exact Module.Projective.of_free
    · let R := Stalk (c.point i)
      let L := (extSc (algebraMap B R)).obj N
      have := stalk_free_of_reflexive h N hr (c.point i)
      have : Module.Free R L := Module.Free.of_equiv
        (localizedExtendEquiv (c.point i : Ideal B).primeCompl N)
      let f : R →+* T i := c.toFactor i
      let := f.toAlgebra
      have : Module.Free (T i) ((extSc f).obj L) :=
        inferInstanceAs (Module.Free (T i) (TensorProduct R (T i) L))
      change Module.Projective (T i) ((extSc (algebraMap B (T i))).obj N)
      rw [← c.overBase i]
      exact Module.Projective.of_equiv' (M := (extSc f).obj L)
        ((ModuleCat.extendScalarsComp (algebraMap B R) f).app N).symm.toLinearEquiv

def linearFunctor (h : Core d T) : Tuple d T ⥤ CohRefl d :=
  (IsReflexive d).lift ((IsTuple d T).ι ⋙ intersectionFunctor d T) (reflexive_intersection h)

/-- `n ↦ 1 ⊗ n`, typed as an element of the extended module. -/
private def linearOne {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {N : ModuleCat.{u} R}
    (n : N) : (extSc f).obj N :=
  unitMap f N n

/-- Maps out of a twice extended module agree once they agree on `1 ⊗ (1 ⊗ n)`. -/
private lemma ext_one₂ {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
    {f : R →+* S} {g : S →+* C} {N : ModuleCat.{u} R} {Z : ModuleCat.{u} C}
    {α β : (extSc g).obj ((extSc f).obj N) ⟶ Z}
    (hαβ : ∀ n : N, α (linearOne g (linearOne f n)) = β (linearOne g (linearOne f n))) : α = β := by
  apply ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).injective
  apply ModuleCat.ExtendScalars.hom_ext
  intro n
  exact hαβ n

private lemma linearOne_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') (n : N) :
    (extSc f).map g (linearOne f n) = linearOne f (g n) := rfl

private lemma eqToHom_app_one {R S : Type u} [CommRing R] [CommRing S] {f g : R →+* S}
    (hfg : f = g)
    (hfun : ModuleCat.extendScalars.{u, u, u} f = ModuleCat.extendScalars.{u, u, u} g)
    (N : ModuleCat.{u} R) (n : N) :
    (eqToHom hfun).app N (linearOne f n) = linearOne g n := by
  subst hfg
  rfl

private lemma compInv_one {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
    (f : R →+* S) (g : S →+* C) (N : ModuleCat.{u} R) (n : N) :
    (ModuleCat.extendScalarsComp f g).inv.app N (linearOne g (linearOne f n)) = linearOne (g.comp f) n := by
  have e : (ModuleCat.extendScalarsComp f g).hom.app N (linearOne (g.comp f) n) = linearOne g (linearOne f n) :=
    ModuleCat.extendScalarsComp_hom_app_one_tmul f g N n
  rw [← e]
  exact ConcreteCategory.congr_hom ((ModuleCat.extendScalarsComp f g).hom_inv_id_app N) _

private lemma compHom_one {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
    (f : R →+* S) (g : S →+* C) (N : ModuleCat.{u} R) (n : N) :
    (ModuleCat.extendScalarsComp f g).hom.app N (linearOne (g.comp f) n) = linearOne g (linearOne f n) :=
  ModuleCat.extendScalarsComp_hom_app_one_tmul f g N n

private lemma etEval_one (X : WeakTuple d T) (m : M X) :
    etEval X (linearOne (toLoc d) m) = inclusion X m :=
  ConcreteCategory.congr_hom (etEval_unit X) m

private lemma locEval_one (h : Core d T) (X : Tuple d T) (i : ι) (m : M X.obj) :
    locEval h X i (linearOne (algebraMap B (T i)) m) = locValue h X i m := by
  have := ((ModuleCat.extendRestrictScalarsAdj (algebraMap B (T i))).homEquiv _ _).apply_symm_apply
    (locValue h X i)
  exact ConcreteCategory.congr_hom this m

private lemma glue_one (N : ModuleCat.{u} B) (i : ι) (n : N) :
    (((baseChange d T).obj N).glue i).hom (linearOne (etMap d T i) (linearOne (toLoc d) n)) =
      linearOne (locMap d T i) (linearOne (algebraMap B (T i)) n) := by
  have hfun : ModuleCat.extendScalars.{u, u, u}
      ((etMap d T i).comp (algebraMap B (Localization.Away d))) =
      ModuleCat.extendScalars.{u, u, u} ((locMap d T i).comp (algebraMap B (T i))) := by
    rw [etMap_comp_algebraMap]
  have e1 := compInv_one (algebraMap B (Localization.Away d)) (etMap d T i) N n
  have e2 := eqToHom_app_one (etMap_comp_algebraMap d T i) hfun N n
  have e3 := compHom_one (algebraMap B (T i)) (locMap d T i) N n
  change (ModuleCat.extendScalarsComp (algebraMap B (T i)) (locMap d T i)).hom.app N
    ((eqToHom hfun).app N
      ((ModuleCat.extendScalarsComp (algebraMap B (Localization.Away d)) (etMap d T i)).inv.app N
        (linearOne (etMap d T i) (linearOne (toLoc d) n)))) = _
  rw [e1, e2, e3]

theorem eval_comm (h : Core d T) (X : Tuple d T) (i : ι) :
    (extSc (etMap d T i)).map (etEval X.obj) ≫ (X.obj.glue i).hom =
      (((baseChange d T).obj (M X.obj)).glue i).hom ≫
        (extSc (locMap d T i)).map (locEval h X i) := by
  apply ext_one₂
  intro m
  have e1 : ((extSc (etMap d T i)).map (etEval X.obj) ≫ (X.obj.glue i).hom)
      (linearOne _ (linearOne _ m)) = inOverlap X.obj i (inclusion X.obj m) := by
    change (X.obj.glue i).hom (linearOne (etMap d T i) (etEval X.obj (linearOne (toLoc d) m))) = _
    rw [etEval_one]
    rfl
  have e2 : ((((baseChange d T).obj (M X.obj)).glue i).hom ≫
      (extSc (locMap d T i)).map (locEval h X i)) (linearOne _ (linearOne _ m)) =
      toInvert (algebraMap B (T i) d) (X.obj.loc i) (locValue h X i m) := by
    change (extSc (locMap d T i)).map (locEval h X i)
      ((((baseChange d T).obj (M X.obj)).glue i).hom
        (linearOne (etMap d T i) (linearOne (toLoc d) m))) = _
    rw [glue_one]
    change linearOne (locMap d T i) (locEval h X i (linearOne (algebraMap B (T i)) m)) = _
    rw [locEval_one]
    rfl
  exact e1.trans ((locValue_spec h X i m).symm.trans e2.symm)

def evalHom (h : Core d T) (X : Tuple d T) :
    (baseChange d T).obj (M X.obj) ⟶ X.obj :=
  ⟨etEval X.obj, locEval h X, eval_comm h X⟩

private lemma weakTuple_isIso {X Y : WeakTuple d T} (f : X ⟶ Y) [IsIso f.et]
    [∀ i, IsIso (f.loc i)] : IsIso f := by
  refine ⟨⟨⟨inv f.et, fun i => inv (f.loc i), fun i => ?_⟩, ?_, ?_⟩⟩
  · rw [Functor.map_inv, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc,
      IsIso.eq_comp_inv]
    exact (f.comm i).symm
  · exact WeakTuple.hom_ext (IsIso.hom_inv_id f.et) (fun i => IsIso.hom_inv_id (f.loc i))
  · exact WeakTuple.hom_ext (IsIso.inv_hom_id f.et) (fun i => IsIso.inv_hom_id (f.loc i))

theorem evalHom_isIso (h : Core d T) (X : Tuple d T) : IsIso (evalHom h X) := by
  have := h.finiteIndex
  have : IsIso (evalHom h X).et := etEval_isIso X.obj
  have : ∀ i, IsIso ((evalHom h X).loc i) := fun i => locEval_isIso h X i
  exact weakTuple_isIso _

theorem eval_natural (h : Core d T) {X Y : Tuple d T} (f : X ⟶ Y) :
    (baseChange d T).map (restrictMap f.hom) ≫ evalHom h Y = evalHom h X ≫ f.hom := by
  refine WeakTuple.hom_ext ?_ (fun i => ?_)
  · change (extSc (toLoc d)).map (restrictMap f.hom) ≫ etEval Y.obj = etEval X.obj ≫ f.hom.et
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change etEval Y.obj (linearOne _ (restrictMap f.hom m)) = f.hom.et (etEval X.obj (linearOne _ m))
    rw [etEval_one, etEval_one]
    rfl
  · change (extSc (algebraMap B (T i))).map (restrictMap f.hom) ≫ locEval h Y i =
      locEval h X i ≫ f.hom.loc i
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change locEval h Y i (linearOne _ (restrictMap f.hom m)) = f.hom.loc i (locEval h X i (linearOne _ m))
    rw [locEval_one, locEval_one]
    apply locUnit_injective h Y i
    refine (locValue_spec h Y i _).trans ?_
    change ((extSc (etMap d T i)).map f.hom.et ≫ (Y.obj.glue i).hom)
        (linearOne (etMap d T i) (inclusion X.obj m)) =
      (extSc (locMap d T i)).map (f.hom.loc i) (linearOne (locMap d T i) (locValue h X i m))
    rw [f.hom.comm i, ModuleCat.comp_apply]
    congr 1
    exact (locValue_spec h X i m).symm

def linearEta (h : Core d T) :
    linearFunctor h ⋙ (IsReflexive d).ι ⋙ baseChange d T ≅ (IsTuple d T).ι :=
  NatIso.ofComponents (fun (X : Tuple d T) => @asIso _ _ _ _ (evalHom h X) (evalHom_isIso h X))
    (fun f => eval_natural h f)

def reconstruct (h : Core d T) {X Y : Tuple d T} (f : M X.obj ⟶ M Y.obj) : X ⟶ Y :=
  ObjectProperty.homMk ((linearEta h).inv.app X ≫ (baseChange d T).map f ≫ (linearEta h).hom.app Y)

theorem restrict_reconstruct (h : Core d T) {X Y : Tuple d T} (f : M X.obj ⟶ M Y.obj) :
    restrictMap (reconstruct h f).hom = f := by
  have hinv : ∀ y, ((linearEta h).inv.app X).et (etEval X.obj y) = y := by
    intro y
    have := congrArg WeakTuple.Hom.et ((linearEta h).hom_inv_id_app X)
    exact ConcreteCategory.congr_hom this y
  ext m
  change etEval Y.obj ((extSc (toLoc d)).map f
    (((linearEta h).inv.app X).et (inclusion X.obj m))) = inclusion Y.obj (f m)
  rw [← etEval_one X.obj m, hinv, linearOne_map, etEval_one]

theorem linear_full (h : Core d T) : (linearFunctor h).Full := by
  refine ⟨fun {X Y} F => ⟨reconstruct h F.hom, ?_⟩⟩
  apply ObjectProperty.hom_ext
  exact restrict_reconstruct h F.hom

theorem linear_faithful (h : Core d T) : (linearFunctor h).Faithful := by
  refine ⟨fun {X Y} f g hfg => ?_⟩
  have hr : restrictMap f.hom = restrictMap g.hom := congrArg (fun φ => φ.hom) hfg
  have e1 := eval_natural h f
  have e2 := eval_natural h g
  rw [hr] at e1
  have := evalHom_isIso h X
  exact ObjectProperty.hom_ext _ ((cancel_epi (evalHom h X)).1 (e1.symm.trans e2))

theorem linear_range (h : Core d T) (X : Tuple d T) :
    Function.Injective (toInvert d ((linearFunctor h).obj X).obj ≫
      (res (toLoc d)).map ((linearEta h).hom.app X).et).hom ∧
    Set.range (toInvert d ((linearFunctor h).obj X).obj ≫
      (res (toLoc d)).map ((linearEta h).hom.app X).et).hom = intersectionSet d T X.obj := by
  have key : (toInvert d ((linearFunctor h).obj X).obj ≫
      (res (toLoc d)).map ((linearEta h).hom.app X).et) = inclusion X.obj := etEval_unit X.obj
  rw [key]
  exact ⟨(lattice X.obj).injective_subtype, Subtype.range_coe_subtype⟩

-- Clause 1 also concerns objects outside the essential image.

section Pull
variable {R C : Type u} [CommRing R] [CommRing C] {φ : R →+* R} {ψ : C →+* C}
  (f : R →+* C) (sq : f.comp φ = ψ.comp f)

-- Restrict twice via the commuting square and transpose over φ.
def pullComparison (V : ModuleCat.{u} C) :
    (extSc φ).obj ((res f).obj V) ⟶ (res f).obj ((extSc ψ).obj V) :=
  ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).symm
    ((res f).map (unitMap ψ V) ≫
      (ModuleCat.restrictScalarsComp'App f ψ (ψ.comp f) rfl _).inv ≫
      (ModuleCat.restrictScalarsComp'App φ f (ψ.comp f) sq.symm _).hom)
end Pull

-- R1 uses two different finite quotients in a Frobenius square.
open scoped ChangeOfRings in
private lemma mem_of_quotMap_injective {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C)
    {r : R} (hr : Function.Injective (principalQuotMap f r)) {x : R}
    (hx : f x ∈ Ideal.span {f r}) : x ∈ Ideal.span {r} := by
  have h0 : principalQuotMap f r (Ideal.Quotient.mk _ x) = principalQuotMap f r 0 := by
    rw [map_zero, principalQuotMap, Ideal.quotientMap_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hr h0)

open scoped ChangeOfRings in
private lemma exists_lift_of_surj {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C) {r : R}
    (hr : Function.Surjective (principalQuotMap f r)) (c : C) :
    ∃ a : R, ∃ t : C, c = f a + f r * t := by
  obtain ⟨q, hq⟩ := hr (Ideal.Quotient.mk _ c)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h : Ideal.Quotient.mk (Ideal.span {f r}) (f a) = Ideal.Quotient.mk _ c := by
    rw [← hq, principalQuotMap, Ideal.quotientMap_mk]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨t, ht⟩ := h
  exact ⟨a, -t, by linear_combination ht⟩

open scoped ChangeOfRings in
/-- The generator `1 ⊗ m` of an extension of scalars, typed in the extended module. -/
private def pullGen {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (M : ModuleCat.{u} R)
    (m : M) : (extSc g).obj M :=
  unitMap g M m

open scoped ChangeOfRings in
private lemma pullGen_smul {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
    (M : ModuleCat.{u} R) (r : R) (m : M) : pullGen g M (r • m) = g r • pullGen g M m :=
  (unitMap g M).hom.map_smul r m

open scoped ChangeOfRings in
private lemma pullGen_add {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
    (M : ModuleCat.{u} R) (m m' : M) : pullGen g M (m + m') = pullGen g M m + pullGen g M m' :=
  (unitMap g M).hom.map_add m m'

open scoped ChangeOfRings in
private lemma pullGen_zero {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
    (M : ModuleCat.{u} R) : pullGen g M 0 = 0 :=
  (unitMap g M).hom.map_zero

open scoped ChangeOfRings in
private lemma map_gen {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
    {M M' : ModuleCat.{u} R} (h : M ⟶ M') (m : M) :
    (extSc g).map h (pullGen g M m) = pullGen g M' (h m) :=
  rfl

open scoped ChangeOfRings in
/-- Elementwise induction on an extension of scalars. -/
private lemma extSc_induction {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
    (M : ModuleCat.{u} R) {p : (extSc g).obj M → Prop}
    (hadd : ∀ x y, p x → p y → p (x + y)) (hgen : ∀ (s : S) (m : M), p (s • pullGen g M m)) :
    ∀ x, p x := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    have h := hgen (show S from s) m
    have e : (show S from s) • pullGen g M m = s ⊗ₜ m :=
      congrArg (fun t : (res g).obj (ModuleCat.of S S) => t ⊗ₜ[R] m) (mul_one (show S from s))
    rwa [e] at h
  | add x y hx hy => exact hadd x y hx hy

section Pull
variable {R C : Type u} [CommRing R] [CommRing C] {φ : R →+* R} {ψ : C →+* C}
  (f : R →+* C) (sq : f.comp φ = ψ.comp f)
open scoped ChangeOfRings in
/-- The comparison, viewed as a map into the intrinsic pullback. -/
private def kap (V : ModuleCat.{u} C) : (extSc φ).obj ((res f).obj V) → (extSc ψ).obj V :=
  fun x => pullComparison f sq V x
end Pull

section Pull
variable {R C : Type u} [CommRing R] [CommRing C] {φ : R →+* R} {ψ : C →+* C}
  (f : R →+* C) (sq : f.comp φ = ψ.comp f)
open scoped ChangeOfRings in
private lemma kap_gen (V : ModuleCat.{u} C) (v : V) :
    kap f sq V (pullGen φ ((res f).obj V) v) = pullGen ψ V v := by
  have h := congrArg (fun h => h.hom v)
    (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).apply_symm_apply
      ((res f).map (unitMap ψ V) ≫
      (ModuleCat.restrictScalarsComp'App f ψ (ψ.comp f) rfl _).inv ≫
      (ModuleCat.restrictScalarsComp'App φ f (ψ.comp f) sq.symm _).hom))
  exact h
end Pull

section Pull
variable {R C : Type u} [CommRing R] [CommRing C] {φ : R →+* R} {ψ : C →+* C}
  (f : R →+* C) (sq : f.comp φ = ψ.comp f)
open scoped ChangeOfRings in
private lemma kap_smul (V : ModuleCat.{u} C) (a : R) (x : (extSc φ).obj ((res f).obj V)) :
    kap f sq V (a • x) = f a • kap f sq V x :=
  (pullComparison f sq V).hom.map_smul a x
end Pull

section Pull
variable {R C : Type u} [CommRing R] [CommRing C] {φ : R →+* R} {ψ : C →+* C}
  (f : R →+* C) (sq : f.comp φ = ψ.comp f)
open scoped ChangeOfRings in
private lemma kap_add (V : ModuleCat.{u} C) (x y : (extSc φ).obj ((res f).obj V)) :
    kap f sq V (x + y) = kap f sq V x + kap f sq V y :=
  (pullComparison f sq V).hom.map_add x y
end Pull

section Pull
variable {R C : Type u} [CommRing R] [CommRing C] {φ : R →+* R} {ψ : C →+* C}
  (f : R →+* C) (sq : f.comp φ = ψ.comp f)
open scoped ChangeOfRings in
private lemma isIso_of_kap_bijective (V : ModuleCat.{u} C)
    (h : Function.Bijective (kap f sq V)) : IsIso (pullComparison f sq V) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr h
end Pull

section Pull
variable {R C : Type u} [CommRing R] [CommRing C] {φ : R →+* R} {ψ : C →+* C}
  (f : R →+* C) (sq : f.comp φ = ψ.comp f)
open scoped ChangeOfRings in
/-- The comparison is invertible when a compatible scalar action makes the generator
`ψ`-semilinear and the comparison `C`-linear. -/
private lemma isIso_of_cModule (V : ModuleCat.{u} C)
    [inst : Module C ((extSc φ).obj ((res f).obj V))]
    (hcompat : ∀ (a : R) (n : (extSc φ).obj ((res f).obj V)), f a • n = a • n)
    (hγ : ∀ (c : C) (v : V), pullGen φ ((res f).obj V) (c • v) = ψ c • pullGen φ ((res f).obj V) v)
    (hκ : ∀ (c : C) (n : (extSc φ).obj ((res f).obj V)),
      kap f sq V (c • n) = c • kap f sq V n) :
    IsIso (pullComparison f sq V) := by
  let NC : ModuleCat.{u} C := ModuleCat.of C ((extSc φ).obj ((res f).obj V))
  let γ : V ⟶ (res ψ).obj NC := ModuleCat.ofHom (Y := (res ψ).obj NC)
    { toFun := fun v => pullGen φ ((res f).obj V) v
      map_add' := fun v w => pullGen_add φ ((res f).obj V) v w
      map_smul' := fun c v => hγ c v }
  let θ : (extSc ψ).obj V ⟶ NC := ((ModuleCat.extendRestrictScalarsAdj ψ).homEquiv _ _).symm γ
  have hθgen : ∀ v : V, θ (pullGen ψ V v) = pullGen φ ((res f).obj V) v := fun v =>
    congrArg (fun h => h.hom v) (((ModuleCat.extendRestrictScalarsAdj ψ).homEquiv _ _).apply_symm_apply γ)
  have hθsmul : ∀ (c : C) (x : (extSc ψ).obj V), θ (c • x) = c • θ x := fun c x =>
    θ.hom.map_smul c x
  have left : ∀ n, θ (kap f sq V n) = n := by
    refine extSc_induction φ ((res f).obj V) (p := fun n => θ (kap f sq V n) = n) ?_ ?_
    · intro x y hx hy
      rw [kap_add, map_add, hx, hy]
    · intro a v
      rw [kap_smul, hθsmul, kap_gen f sq V v, hθgen v]
      exact hcompat a _
  have surj : ∀ x, x ∈ Set.range (kap f sq V) := by
    refine extSc_induction ψ V (p := fun x => x ∈ Set.range (kap f sq V)) ?_ ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, kap_add f sq V x y⟩
    · intro c v
      exact ⟨c • pullGen φ _ v, by rw [hκ, kap_gen]⟩
  refine isIso_of_kap_bijective f sq V ⟨fun x y h => ?_, fun x => surj x⟩
  rw [← left x, ← left y, h]
end Pull

open scoped ChangeOfRings in
theorem trunc_dvd {R C : Type u} [CommRing R] [CommRing C] (f : R →+* C) {r t : R}
    (ht : t ∣ r) (hr : Function.Bijective (principalQuotMap f r)) :
    Function.Bijective (principalQuotMap f t) := by
  obtain ⟨e, rfl⟩ := ht
  constructor
  · apply Ideal.quotientMap_injective'
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hx
    obtain ⟨c, hc⟩ := hx
    obtain ⟨b, y, hb⟩ := exists_lift_of_surj f hr.2 c
    have hm : f (x - t * b) ∈ Ideal.span {f (t * e)} := by
      rw [Ideal.mem_span_singleton']
      refine ⟨y * f t, ?_⟩
      rw [map_sub, ← hc, hb, map_mul, map_mul]
      ring
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (mem_of_quotMap_injective f hr.1 hm)
    rw [Ideal.mem_span_singleton']
    exact ⟨b + z * e, by linear_combination hz⟩
  · intro y
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, s, ha⟩ := exists_lift_of_surj f hr.2 c
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [principalQuotMap, Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨-(f e * s), by rw [ha, map_mul]; ring⟩

open scoped ChangeOfRings in
private lemma extSc_annihilated {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
    (V : ModuleCat.{u} R) (r : R) (h : ∀ v : V, r • v = 0) :
    ∀ n : (extSc g).obj V, g r • n = 0 := by
  refine extSc_induction g V (p := fun n => g r • n = 0) ?_ ?_
  · intro x y hx hy
    rw [smul_add, hx, hy, add_zero]
  · intro s v
    rw [smul_comm (g r) s, ← pullGen_smul, h, pullGen_zero, smul_zero]

open scoped ChangeOfRings in
/-- Transport scalars through the isomorphism of the two principal quotients. -/
private lemma exists_quotient_action {R C : Type u} [CommRing R] [CommRing C]
    (f : R →+* C) (r : R) (hf : Function.Bijective (principalQuotMap f r))
    (N : ModuleCat.{u} R) (hn : ∀ x : N, r • x = 0) :
    ∃ _ : Module C N, ∀ (a : R) (x : N), f a • x = a • x := by
  let I : Ideal R := Ideal.span {r}
  let ρ := algebraMap R (Module.End R N)
  have hI : I ≤ RingHom.ker ρ := by
    rw [show I = Ideal.span {r} from rfl, Ideal.span_singleton_le_iff_mem]
    exact LinearMap.ext (fun x => hn x)
  let e := RingEquiv.ofBijective (principalQuotMap f r) hf
  let act := ((Ideal.Quotient.lift I ρ (fun x hx => hI hx)).comp e.symm.toRingHom).comp
    (Ideal.Quotient.mk (Ideal.span {f r}))
  refine ⟨Module.compHom N act, ?_⟩
  intro a x
  change ((Ideal.Quotient.lift I ρ (fun _ hx => hI hx)) (e.symm (Ideal.Quotient.mk _ (f a)))) x = a • x
  have ha : Ideal.Quotient.mk _ (f a) = e (Ideal.Quotient.mk I a) := rfl
  rw [ha, e.symm_apply_apply]
  rfl

open scoped ChangeOfRings in
theorem pullComparison_twoQuotients {R C : Type u} [CommRing R] [CommRing C]
    (φ : R →+* R) (ψ : C →+* C) (f : R →+* C) (sq : f.comp φ = ψ.comp f) (r : R)
    (hsource : Function.Bijective (principalQuotMap f r))
    (htarget : Function.Bijective (principalQuotMap f (φ r)))
    (V : ModuleCat.{u} C) (hv : ∀ v : V, f r • v = 0) :
    IsIso (pullComparison f sq V) := by
  let N := (extSc φ).obj ((res f).obj V)
  have hN := extSc_annihilated φ ((res f).obj V) r hv
  obtain ⟨inst, hcompat⟩ := exists_quotient_action f (φ r) htarget N hN
  have comm (a : R) : ψ (f a) = f (φ a) := (RingHom.congr_fun sq a).symm
  have hkill (x : N) : ψ (f r) • x = 0 := by rw [comm, hcompat, hN]
  have hkill' := extSc_annihilated ψ V (f r) hv
  apply isIso_of_cModule f sq V hcompat
  · intro c v
    obtain ⟨a, t, rfl⟩ := exists_lift_of_surj f hsource.2 c
    rw [add_smul, mul_comm (f r), mul_smul, hv, smul_zero, add_zero,
      map_add, map_mul, add_smul, mul_smul, hkill, smul_zero, add_zero, comm, hcompat]
    exact pullGen_smul φ ((res f).obj V) a v
  · intro c x
    obtain ⟨a, t, rfl⟩ := exists_lift_of_surj f htarget.2 c
    rw [add_smul, mul_comm (f (φ r)), mul_smul, hcompat (φ r), hN, smul_zero, add_zero,
      add_smul, mul_smul, ← comm, hkill', smul_zero, add_zero, hcompat, kap_smul]

open scoped ChangeOfRings in
/-- A unit acting on the input gives an invertible action of its twisted scalar on the output. -/
private lemma twisted_scalar_unit {R C : Type u} [CommRing R] [CommRing C]
    (f : R →+* C) (φ : R →+* R) (V : ModuleCat.{u} C) (s : R) (hs : IsUnit (f s)) :
    IsUnit (algebraMap R (Module.End R ((extSc φ).obj ((res f).obj V))) (φ s)) := by
  let e := (LinearEquiv.smulOfUnit (M := V) hs.unit).toModuleIso
  let e' := (extSc φ).mapIso ((res f).mapIso e)
  apply (Module.End.isUnit_iff _).mpr
  have eqv : ∀ x, (algebraMap R (Module.End R ((extSc φ).obj ((res f).obj V))) (φ s)) x =
      e'.hom x := by
    refine extSc_induction φ ((res f).obj V) (p := fun x => φ s • x = e'.hom x) ?_ ?_
    · intro x y hx hy
      rw [smul_add, map_add, hx, hy]
    · intro a v
      rw [smul_comm (φ s) a, ← pullGen_smul, map_smul]
      rfl
  exact (funext eqv) ▸ e'.toLinearEquiv.bijective

open scoped ChangeOfRings in
theorem pullComparison_localization {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
    (S : Submonoid R) [IsLocalization S C] (φ : R →+* R) (ψ : C →+* C)
    (sq : (algebraMap R C).comp φ = ψ.comp (algebraMap R C))
    (hr : ∀ s : S, ∃ m : ℕ, (s : R) ∣ (φ s)^m) (V : ModuleCat.{u} C) :
    IsIso (pullComparison (algebraMap R C) sq V) := by
  let f := algebraMap R C
  let N := (extSc φ).obj ((res f).obj V)
  let ρ := algebraMap R (Module.End R N)
  have hlocal : IsLocalizedModule S (LinearMap.id : N →ₗ[R] N) := by
    constructor
    · intro s
      obtain ⟨m, b, hb⟩ := hr s
      have hu := (twisted_scalar_unit f φ V s (IsLocalization.map_units C s)).pow m
      change IsUnit ((ρ (φ s)) ^ m) at hu
      rw [← map_pow, hb, map_mul] at hu
      exact (((Commute.all (s : R) b).map ρ).isUnit_mul_iff.mp hu).1
    · intro x
      exact ⟨(x, 1), one_smul R x⟩
    · intro x y he
      exact ⟨1, congrArg _ he⟩
  let := IsLocalizedModule.module (A := C) S (LinearMap.id : N →ₗ[R] N)
  let := IsLocalizedModule.isScalarTower_module (A := C) S (LinearMap.id : N →ₗ[R] N)
  have hcomp (a : R) (x : N) : f a • x = a • x := IsScalarTower.algebraMap_smul C a x
  have comm (a : R) : ψ (f a) = f (φ a) := (RingHom.congr_fun sq a).symm
  have hgen (a : R) (v : V) : pullGen φ ((res f).obj V) (f a • v) =
      ψ (f a) • pullGen φ ((res f).obj V) v := by
    rw [comm, hcomp]
    exact pullGen_smul φ ((res f).obj V) a v
  apply isIso_of_cModule f sq V hcomp
  · intro c v
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S c
    change c * f s = f a at hs
    apply (LinearEquiv.smulOfUnit (M := N) ((IsLocalization.map_units C s).map ψ).unit).injective
    change ψ (f s) • pullGen φ ((res f).obj V) (c • v) =
      ψ (f s) • (ψ c • pullGen φ ((res f).obj V) v)
    rw [← hgen, ← mul_smul, mul_comm (f s), hs, hgen, ← mul_smul, ← map_mul, mul_comm, hs]
  · intro c x
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S c
    change c * f s = f a at hs
    apply (LinearEquiv.smulOfUnit (M := (extSc ψ).obj V) (IsLocalization.map_units C s).unit).injective
    change f s • kap f sq V (c • x) = f s • (c • kap f sq V x)
    rw [← kap_smul, ← hcomp, ← mul_smul, mul_comm (f s), hs, hcomp, kap_smul,
      ← mul_smul, mul_comm (f s), hs]

open scoped ChangeOfRings in
private lemma dvd_pow_of_radical_eq {R : Type u} [CommRing R] {a b : R}
    (h : (Ideal.span {a}).radical = (Ideal.span {b}).radical) :
    ∃ n : ℕ, a ∣ b ^ n := by
  have hb : b ∈ (Ideal.span {a}).radical := h ▸ Ideal.le_radical (Ideal.mem_span_singleton_self b)
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hb
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

open scoped ChangeOfRings in
theorem etPull_isIso (D : FrobData d T) (hf : FrobFacts D)
    (V : ModuleCat.{u} (Localization.Away d)) :
    IsIso (pullComparison (toLoc d) D.toLoc_comp V) := by
  apply pullComparison_localization (Submonoid.powers d)
  intro s
  exact dvd_pow_of_radical_eq (hf.radicals s).symm

open scoped ChangeOfRings in
private lemma pullComparison_comp_isIso {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
    {φ : R →+* R} {σ : A →+* A} {ψ : C →+* C} (f : R →+* A) (g : A →+* C)
    (k : R →+* C) (hk : g.comp f = k) (sf : f.comp φ = σ.comp f)
    (sg : g.comp σ = ψ.comp g) (sk : k.comp φ = ψ.comp k) (V : ModuleCat.{u} C)
    [IsIso (pullComparison f sf ((res g).obj V))] [IsIso (pullComparison g sg V)] :
    IsIso (pullComparison k sk V) := by
  let e := ModuleCat.restrictScalarsComp'App f g k hk.symm
  let t := (extSc φ).map (e V).hom ≫ pullComparison f sf ((res g).obj V) ≫
    (res f).map (pullComparison g sg V) ≫ (e ((extSc ψ).obj V)).inv
  have eqt : pullComparison k sk V = t := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro v
    change kap k sk V (pullGen φ _ v) =
      kap g sg V (kap f sf ((res g).obj V) ((extSc φ).map (e V).hom (pullGen φ _ v)))
    rw [map_gen, kap_gen k sk V v, kap_gen f sf ((res g).obj V) ((e V).hom v)]
    exact (kap_gen g sg V v).symm
  rw [eqt]
  dsimp only [t]
  infer_instance

-- V is a module over the COMPLETED factor, restricted to B on the source only.

open scoped ChangeOfRings in
theorem pullComparison_bounded (D : FrobData d T) (h : Core d T) (hf : FrobFacts D)
    (i : ι) (V : ModuleCat.{u} (T i)) (k : ℕ)
    (hk : ∀ v : V, (algebraMap B (T i) d) ^ k • v = 0) :
    IsIso (pullComparison (algebraMap B (T i)) (D.algebraMap_comp i) V) := by
  rcases h.charts with hzero | ⟨c, hc⟩
  · apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let := Module.subsingleton B ((extSc D.φB).obj ((res (algebraMap B (T i))).obj V))
    let := Module.subsingleton B ((res (algebraMap B (T i))).obj ((extSc (D.φT i)).obj V))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  let P : Ideal B := c.point i
  let S := P.primeCompl
  let A := Stalk (c.point i)
  let f := algebraMap B A
  let g := c.toFactor i
  have hS : S ≤ S.comap D.φB := by
    intro b hb hφ
    obtain ⟨m, hm⟩ := dvd_pow_of_radical_eq (hf.radicals b)
    exact hb ((inferInstance : P.IsPrime).mem_of_pow_mem (n := m) (P.mem_of_dvd hm hφ))
  let σ : A →+* A := IsLocalization.map A D.φB hS
  have sf : f.comp D.φB = σ.comp f := (IsLocalization.map_comp hS).symm
  have sg : g.comp σ = (D.φT i).comp g := by
    apply IsLocalization.ringHom_ext S
    rw [RingHom.comp_assoc, ← sf, ← RingHom.comp_assoc, c.overBase i, D.algebraMap_comp,
      RingHom.comp_assoc, c.overBase i]
  have := pullComparison_localization S D.φB σ sf
    (fun s => dvd_pow_of_radical_eq (hf.radicals s).symm) ((res g).obj V)
  have hs : Function.Bijective (principalQuotMap g ((f d) ^ k)) := hc.trunc i k
  obtain ⟨m, hm⟩ := dvd_pow_of_radical_eq (hf.radicals d)
  have hdiv : σ ((f d) ^ k) ∣ (f d) ^ (m * k) := by
    rw [map_pow, ← show f (D.φB d) = σ (f d) from RingHom.congr_fun sf d, pow_mul]
    simpa only [map_pow] using pow_dvd_pow_of_dvd (map_dvd f hm) k
  have ht := trunc_dvd g hdiv (hc.trunc i (m * k))
  have hv (v : V) : g (f d ^ k) • v = 0 := by
    rw [map_pow, show g (f d) = algebraMap B (T i) d from RingHom.congr_fun (c.overBase i) d]
    exact hk v
  have := pullComparison_twoQuotients σ (D.φT i) g sg ((f d) ^ k) hs ht V hv
  exact pullComparison_comp_isIso f g _ (c.overBase i) sf sg (D.algebraMap_comp i) V

open scoped ChangeOfRings in
private def comparisonNat {R C : Type u} [CommRing R] [CommRing C] {φ : R →+* R} {ψ : C →+* C}
    (f : R →+* C) (sq : f.comp φ = ψ.comp f) : res f ⋙ extSc φ ⟶ extSc ψ ⋙ res f where
  app := pullComparison f sq
  naturality {V W} p := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro v
    change kap f sq W ((extSc φ).map ((res f).map p) (pullGen φ _ v)) =
      (extSc ψ).map p (kap f sq V (pullGen φ _ v))
    rw [map_gen, kap_gen f sq W (((res f).map p) v), kap_gen f sq V v]
    rfl

open scoped ChangeOfRings in
open CategoryTheory.Limits in
private lemma comparison_of_torsion_stages {R C : Type u} [CommRing R] [CommRing C]
    {φ : R →+* R} {ψ : C →+* C} (f : R →+* C) (sq : f.comp φ = ψ.comp f)
    (V : ModuleCat.{u} C) (r : C) (ht : ∀ v : V, ∃ k : ℕ, r ^ k • v = 0)
    (hb : ∀ k : ℕ, IsIso (pullComparison f sq (ModuleCat.of C (Submodule.torsionBy C V (r ^ k))))) :
    IsIso (pullComparison f sq V) := by
  let U (k : ℕ) := Submodule.torsionBy C V (r ^ k)
  have mono : Monotone U := fun i j hij =>
    Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow r hij)
  let K : ℕ ⥤ ModuleCat.{u} C := {
    obj := fun k => ModuleCat.of C (U k)
    map := fun g => ModuleCat.ofHom (Submodule.inclusion (mono (leOfHom g)))
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  let c : Cocone K := {
    pt := V
    ι := { app := fun k => ModuleCat.ofHom (U k).subtype
           naturality := fun _ _ _ => rfl } }
  have hc : IsColimit c := by
    let := reflectsSmallestFilteredColimits_of_reflectsFilteredColimits (forget (ModuleCat.{u} C))
    apply isColimitOfReflects (forget (ModuleCat.{u} C))
    apply Types.FilteredColimit.isColimitOf'
    · intro x
      obtain ⟨k, hk⟩ := ht x
      exact ⟨k, ⟨x, hk⟩, rfl⟩
    · intro k x y he
      exact ⟨k, 𝟙 k, congrArg _ (Subtype.ext he : x = y)⟩
  let α := comparisonNat f sq
  have (k : ℕ) : IsIso ((Functor.whiskerLeft K α).app k) := hb k
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft K α)
  exact isIso_app_coconePt_of_preservesColimit K α c hc

open scoped ChangeOfRings in
theorem pullComparison_torsion (D : FrobData d T) (h : Core d T) (hf : FrobFacts D)
    (i : ι) (V : ModuleCat.{u} (T i))
    (ht : ∀ v : V, ∃ k : ℕ, (algebraMap B (T i) d) ^ k • v = 0) :
    IsIso (pullComparison (algebraMap B (T i)) (D.algebraMap_comp i) V) := by
  apply comparison_of_torsion_stages _ _ V _ ht
  intro k
  exact pullComparison_bounded D h hf i _ k (fun v => Subtype.ext v.property)

open scoped ChangeOfRings in
theorem intrinsic_exact (D : FrobData d T) (X : WeakTuple d T) (i : ι) :
    Function.Exact (((extSc (D.φT i)).map (toInvert (algebraMap B (T i) d) (X.loc i))).hom)
      (((extSc (D.φT i)).map (toDefect X i)).hom) := by
  let L := toInvert (algebraMap B (T i) d) (X.loc i)
  have he : Function.Exact L.hom (toDefect X i).hom := fun x =>
    Submodule.Quotient.mk_eq_zero (integral X i)
  exact lTensor_exact ((res (D.φT i)).obj (ModuleCat.of (T i) (T i))) he
    (integral X i).mkQ_surjective

open scoped ChangeOfRings in
theorem pulled_kernel (D : FrobData d T) (h : Core d T) (hf : FrobFacts D) (X : WeakTuple d T)
    (y : (extSc D.φB).obj (etRes X)) :
    y ∈ Set.range (((extSc D.φB).map (inclusion X)).hom) ↔
      ∀ i, (((extSc D.φB).map (defectArrow X i)) ≫
        pullComparison (algebraMap B (T i)) (D.algebraMap_comp i) (defect X i)) y = 0 := by
  classical
  let := h.finiteIndex
  let := Fintype.ofFinite ι
  let Q := (res D.φB).obj (ModuleCat.of B B)
  let W (i : ι) := (res (algebraMap B (T i))).obj (defect X i)
  let p := LinearMap.pi (fun i => (defectArrow X i).hom)
  have he : Function.Exact (inclusion X).hom p := by
    rw [LinearMap.exact_iff, LinearMap.ker_pi, ← kernel_intersection]
    exact (lattice X).range_subtype.symm
  have hflat : Module.Flat B Q := hf.flat
  have hex := Module.Flat.lTensor_exact Q he
  let e := TensorProduct.piRight B B Q (fun i => ↥(W i))
  have coord (x : (extSc D.φB).obj (etRes X)) (i : ι) :
      e ((p.lTensor Q) x) i = ((extSc D.φB).map (defectArrow X i)) x := by
    induction x using TensorProduct.inductionOn with
    | tmul a v => rfl
    | add x y hx hy =>
      rw [map_add, map_add, Pi.add_apply, hx, hy]
      exact (((extSc D.φB).map (defectArrow X i)).hom.map_add x y).symm
  refine (hex y).symm.trans ?_
  rw [← e.map_eq_zero_iff, funext_iff]
  apply forall_congr'
  intro i
  rw [coord]
  let g := pullComparison (algebraMap B (T i)) (D.algebraMap_comp i) (defect X i)
  have := pullComparison_torsion D h hf i (defect X i) (defect_torsion X i)
  have inj := ((ConcreteCategory.isIso_iff_bijective g).mp inferInstance).1
  exact ⟨fun hz => (congrArg g.hom hz).trans g.hom.map_zero,
    fun hz => inj (hz.trans g.hom.map_zero.symm)⟩

theorem unit_invert_isIso {R : Type u} [CommRing R] (e : R) (he : IsUnit e) (V : ModuleCat.{u} R) :
    IsIso (toInvert e V) := by
  let : IsLocalization.Away e R := IsLocalization.away_of_isUnit_of_bijective R he Function.bijective_id
  have hb := IsLocalization.bijective (Submonoid.powers e) (toLoc e) (RingHom.comp_id _)
  let E := RingEquiv.ofBijective (toLoc e) hb
  have : (res (toLoc e)).IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv E
  change IsIso ((ModuleCat.extendRestrictScalarsAdj (toLoc e)).unit.app V)
  infer_instance

def etFrobValue (D : FrobData d T) (X : WeakFrobTuple D) (x : X.et.M) : X.et.M :=
  letI := unit_invert_isIso (toLoc d d) (IsLocalization.Away.algebraMap_isUnit d) X.et.M
  inv (toInvert (toLoc d d) X.et.M)
    (X.et.frob (unitMap (frobToLoc D.φet (toLoc d d)) X.et.M x))

def underlying {D : FrobData d T} (X : FrobTuple D) : Tuple d T := ⟨X.obj.toWeakTuple, X.property.1⟩

def forgetArrow {D : FrobData d T} {X Y : WeakFrobTuple D} (f : X ⟶ Y) :
    X.toWeakTuple ⟶ Y.toWeakTuple :=
  ⟨f.et.hom, fun i => (f.loc i).hom, fun i => congrArg WeakFrobMod.Hom.hom (f.comm i)⟩

/-- The unit tensor in the extended carrier, with its target scalar ring visible. -/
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

private lemma etEval_gen (X : WeakTuple d T) (x : M X) :
    etEval X (gen (toLoc d) x) = inclusion X x :=
  ConcreteCategory.congr_hom (etEval_unit X) x

/-- Remove the redundant localization of the intrinsic étale Frobenius. -/
private def etAction (D : FrobData d T) (X : WeakFrobTuple D) :
    (extSc D.φet).obj X.et.M ⟶ X.et.M :=
  let e := toLoc d d
  let := unit_invert_isIso e (IsLocalization.Away.algebraMap_isUnit d) X.et.M
  toInvert e _ ≫ (res (toLoc e)).map
      ((ModuleCat.extendScalarsComp D.φet (toLoc e)).inv.app X.et.M ≫ X.et.frob) ≫
    inv (toInvert e X.et.M)

private lemma etAction_gen (D : FrobData d T) (X : WeakFrobTuple D) (x : X.et.M) :
    etAction D X (gen D.φet x) = etFrobValue D X x := by
  let e := toLoc d d
  let := unit_invert_isIso e (IsLocalization.Away.algebraMap_isUnit d) X.et.M
  exact congrArg (fun z => inv (toInvert e X.et.M) (X.et.frob z))
    (gen_comp_inv D.φet (toLoc e) x)

/-- Transport the étale linearization across scalar composition and étale evaluation. -/
private def transportedFrob (D : FrobData d T) (h : Core d T) (X : FrobTuple D) :
    (frobPullbackInvert D.φB d).obj (M (underlying X).obj) ⟶ (invert d).obj (M (underlying X).obj) := by
  let : Finite ι := h.finiteIndex
  let ev := etEval (underlying X).obj
  let ei : IsIso ev := etEval_isIso (underlying X).obj
  exact (eqToIso (congrArg extSc.{u} D.toLoc_comp)).hom.app _ ≫
    (ModuleCat.extendScalarsComp (toLoc d) D.φet).hom.app _ ≫
    (extSc D.φet).map (etEval (underlying X).obj) ≫ etAction D X.obj ≫ @inv _ _ _ _ ev ei

private lemma transportedFrob_gen (D : FrobData d T) (h : Core d T) (X : FrobTuple D)
    (x : M (underlying X).obj) :
    etEval (underlying X).obj (transportedFrob D h X (gen (frobToLoc D.φB d) x)) =
      etFrobValue D X.obj (inclusion (underlying X).obj x) := by
  let := h.finiteIndex
  let := etEval_isIso (underlying X).obj
  unfold transportedFrob
  simp only [ModuleCat.comp_apply, eqToIso.hom]
  rw [gen_cast D.toLoc_comp, gen_comp, gen_map, etEval_gen]
  exact (ConcreteCategory.congr_hom (IsIso.inv_hom_id (etEval (underlying X).obj)) _).trans
    (etAction_gen D X.obj _)

theorem existsUnique_structure (D : FrobData d T) (h : Core d T) (X : FrobTuple D) :
    ∃! F : (frobPullbackInvert D.φB d).obj (M (underlying X).obj) ⟶
        (invert d).obj (M (underlying X).obj), ∀ x : M (underlying X).obj,
      etEval (underlying X).obj (F (unitMap (frobToLoc D.φB d) _ x)) =
        etFrobValue D X.obj (inclusion (underlying X).obj x) := by
  let := h.finiteIndex
  let := etEval_isIso (underlying X).obj
  refine ⟨transportedFrob D h X, transportedFrob_gen D h X, fun F hF => ?_⟩
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  apply (ConcreteCategory.bijective_of_isIso (etEval (underlying X).obj)).1
  exact (hF x).trans (transportedFrob_gen D h X x).symm

def frobObject (D : FrobData d T) (h : Core d T) (X : FrobTuple D) : WeakFrobMod D.φB d where
  M := M (underlying X).obj
  frob := (existsUnique_structure D h X).exists.choose

theorem strong_frobObject (D : FrobData d T) (h : Core d T) (hf : FrobFacts D) (X : FrobTuple D) :
    IsFrobenius D.φB d (frobObject D h X) := by
  refine ⟨finite_intersection h (underlying X), ?_⟩
  have eqF : (frobObject D h X).frob = transportedFrob D h X :=
    (existsUnique_structure D h X).unique (Proof.existsUnique_structure D h X).exists.choose_spec
      (transportedFrob_gen D h X)
  rw [eqF]
  let := h.finiteIndex
  let := etEval_isIso (underlying X).obj
  let e := toLoc d d
  let := unit_invert_isIso e (IsLocalization.Away.algebraMap_isUnit d) X.obj.et.M
  let := unit_invert_isIso e (IsLocalization.Away.algebraMap_isUnit d) ((extSc D.φet).obj X.obj.et.M)
  let := X.property.2.1.2
  have : IsIso (etAction D X.obj) := by unfold etAction; infer_instance
  dsimp only [transportedFrob]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_)))
  · exact ((eqToIso (congrArg extSc.{u} D.toLoc_comp)).app _).isIso_hom
  · exact ((ModuleCat.extendScalarsComp (toLoc d) D.φet).app _).isIso_hom
  · exact (extSc D.φet).map_isIso _
  · assumption
  · exact (asIso (etEval (underlying X).obj)).isIso_inv

private lemma structure_gen (D : FrobData d T) (h : Core d T) (X : FrobTuple D)
    (x : M (underlying X).obj) :
    etEval (underlying X).obj ((frobObject D h X).frob (gen (frobToLoc D.φB d) x)) =
      etFrobValue D X.obj (inclusion (underlying X).obj x) :=
  (Proof.existsUnique_structure D h X).exists.choose_spec x

private lemma etValue_unit (D : FrobData d T) (X : WeakFrobTuple D) (x : X.et.M) :
    gen (toLoc (toLoc d d)) (etFrobValue D X x) =
      X.et.frob (gen (frobToLoc D.φet (toLoc d d)) x) := by
  let := unit_invert_isIso (toLoc d d) (IsLocalization.Away.algebraMap_isUnit d) X.et.M
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (toInvert (toLoc d d) X.et.M)) _

private lemma etValue_natural (D : FrobData d T) {X Y : WeakFrobTuple D}
    (f : X ⟶ Y) (x : X.et.M) : etFrobValue D Y (f.et.hom x) = f.et.hom (etFrobValue D X x) := by
  let e := toLoc d d
  let := unit_invert_isIso e (IsLocalization.Away.algebraMap_isUnit d) Y.et.M
  apply (ConcreteCategory.bijective_of_isIso (toInvert e Y.et.M)).1
  change gen (toLoc e) _ = gen (toLoc e) _
  rw [etValue_unit, ← gen_map (toLoc e) f.et.hom, etValue_unit]
  exact ConcreteCategory.congr_hom f.et.comm (gen (frobToLoc D.φet e) x)

theorem frobMap_comm (D : FrobData d T) (h : Core d T) {X Y : FrobTuple D} (f : X ⟶ Y) :
    (frobPullbackInvert D.φB d).map (restrictMap (forgetArrow f.hom)) ≫ (frobObject D h Y).frob =
      (frobObject D h X).frob ≫ (invert d).map (restrictMap (forgetArrow f.hom)) := by
  let := h.finiteIndex
  let := etEval_isIso (underlying Y).obj
  have nat := congrArg WeakTuple.Hom.et
    (eval_natural h (X := underlying X) (Y := underlying Y) (ObjectProperty.homMk (forgetArrow f.hom)))
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  apply (ConcreteCategory.bijective_of_isIso (etEval (underlying Y).obj)).1
  change etEval _ ((frobObject D h Y).frob (gen _ (restrictMap (forgetArrow f.hom) x))) =
    etEval _ ((invert d).map _ ((frobObject D h X).frob (gen _ x)))
  refine (structure_gen D h Y _).trans ?_
  refine (etValue_natural D f.hom (inclusion _ x)).trans ?_
  exact (congrArg f.hom.et.hom (structure_gen D h X x).symm).trans
    (ConcreteCategory.congr_hom nat _).symm

def weakFrobFunctor (D : FrobData d T) (h : Core d T) : FrobTuple D ⥤ WeakFrobMod D.φB d where
  obj := frobObject D h
  map f := ⟨restrictMap (forgetArrow f.hom), frobMap_comm D h f⟩
  map_id _ := WeakFrobMod.hom_ext rfl
  map_comp _ _ := WeakFrobMod.hom_ext rfl

def frobFunctor (D : FrobData d T) (h : Core d T) (hf : FrobFacts D) :
    FrobTuple D ⥤ CohReflFrob d D.φB :=
  (IsReflexiveFrob d D.φB).lift (weakFrobFunctor D h)
    (fun X => ⟨reflexive_intersection h (underlying X), strong_frobObject D h hf X⟩)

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
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
private lemma double_ext (f : R →+* S) (g : S →+* C) {V : ModuleCat.{u} R} {W : ModuleCat.{u} C}
    {a b : (extSc g).obj ((extSc f).obj V) ⟶ W}
    (hab : ∀ x : V, a (gen g (gen f x)) = b (gen g (gen f x))) : a = b := by
  apply ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).injective
  exact ModuleCat.ExtendScalars.hom_ext hab
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
private lemma gen_induction (f : R →+* S) {V : ModuleCat.{u} R} (P : (extSc f).obj V → Prop)
    (hgen : ∀ x : V, P (gen f x)) (hsmul : ∀ (s : S) z, P z → P (s • z))
    (hadd : ∀ z w, P z → P w → P (z + w)) (z : (extSc f).obj V) : P z := by
  induction z using TensorProduct.inductionOn with
  | tmul s v =>
    have hs := ModuleCat.ExtendScalars.smul_tmul f s (1 : S) v
    rw [@mul_one S _ s] at hs
    exact hs ▸ hsmul s (gen f v) (hgen v)
  | add z w hz hw => exact hadd z w hz hw
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
private lemma gen_add (f : R →+* S) {V : ModuleCat.{u} R} (x y : V) :
    gen f (x+y) = gen f x + gen f y := (unitMap f V).hom.map_add x y
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
private lemma gen_smul (f : R →+* S) {V : ModuleCat.{u} R} (r : R) (x : V) :
    gen f (r • x) = f r • gen f x := (unitMap f V).hom.map_smul r x
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
/-- The map on already-localized elements induced by a base change. -/
private def locGen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (z : (invert r).obj V) : (invert s).obj ((extSc f).obj V) :=
  (baseChangeInvertIso f he).hom.app V (gen (locHom f he) z)
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
private lemma locGen_gen (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R} (v : V) :
    locGen f he (gen (toLoc r) v) = gen (toLoc s) (gen f v) :=
  square_gen _ _ _ _ (locHom_comp_toLoc f he) v
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
private lemma locGen_add (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (z w : (invert r).obj V) : locGen f he (z+w) = locGen f he z + locGen f he w := by
  unfold locGen
  rw [gen_add]
  exact ((baseChangeInvertIso f he).hom.app V).hom.map_add _ _
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
private lemma locGen_smul (f : R →+* S) (he : f r = s) {V : ModuleCat.{u} R}
    (a : Localization.Away r) (z : (invert r).obj V) :
    locGen f he (a • z) = locHom f he a • locGen f he z := by
  unfold locGen
  rw [gen_smul]
  exact ((baseChangeInvertIso f he).hom.app V).hom.map_smul _ _
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
private lemma locHom_loc (r : R) : locHom (toLoc r) (rfl : toLoc r r = _) = toLoc (toLoc r r) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  exact locHom_comp_toLoc _ rfl
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
private lemma locGen_loc (r : R) {V : ModuleCat.{u} R} (z : (invert r).obj V) :
    locGen (toLoc r) rfl z = gen (toLoc (toLoc r r)) z := by
  induction z using gen_induction (toLoc r) with
  | hgen v => exact locGen_gen _ rfl v
  | hsmul a z hz => rw [locGen_smul, gen_smul, locHom_loc, hz]
  | hadd z w hz hw => rw [locGen_add, gen_add, hz, hw]
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
private lemma changed_frob_apply (f : R →+* S) (hf : f.comp φ = ψ.comp f) (he : f r = s)
    (N : WeakFrobMod φ r) (z : (frobPullbackInvert ψ s).obj ((extSc f).obj N.M)) :
    (((WeakFrobMod.baseChange f hf he).obj N).frob z : (invert s).obj ((extSc f).obj N.M)) =
      (baseChangeInvertIso f he).hom.app N.M
        ((extSc (locHom f he)).map N.frob ((baseChangeFrobIso f hf he).hom.app N.M z)) := rfl
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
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
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
private lemma twice_changed_frob_gen {t : C} {χ : C →+* C}
    (f : R →+* S) (hf : f.comp φ = ψ.comp f) (hr : f r = s)
    (g : S →+* C) (hg : g.comp ψ = χ.comp g) (hs : g s = t)
    (N : WeakFrobMod φ r) (x : N.M) :
    ((WeakFrobMod.baseChange g hg hs).obj ((WeakFrobMod.baseChange f hf hr).obj N)).frob
        (gen (frobToLoc χ t) (V := (extSc g).obj ((extSc f).obj N.M))
          (gen g (V := (extSc f).obj N.M) (gen f (V := N.M) x))) =
      locGen g hs (V := (extSc f).obj N.M) (locGen f hr (V := N.M) (N.frob (gen (frobToLoc φ r) x))) :=
  (changed_frob_gen g hg hs ((WeakFrobMod.baseChange f hf hr).obj N) (gen f (V := N.M) x)).trans
    (congrArg (locGen g hs (V := (extSc f).obj N.M)) (changed_frob_gen f hf hr N x))
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
private lemma localized_frob_gen {ψ' : Localization.Away r →+* Localization.Away r}
    (hf : (toLoc r).comp φ = ψ'.comp (toLoc r)) (N : WeakFrobMod φ r) (x : N.M) :
    (((WeakFrobMod.baseChange (toLoc r) hf rfl).obj N).frob
        (gen (frobToLoc ψ' (toLoc r r)) (V := (invert r).obj N.M) (gen (toLoc r) (V := N.M) x)) :
          (invert (toLoc r r)).obj ((invert r).obj N.M)) =
      gen (toLoc (toLoc r r)) (V := (invert r).obj N.M) (N.frob (gen (frobToLoc φ r) x)) := by
  have h := changed_frob_gen (toLoc r) hf (rfl : toLoc r r = toLoc r r) N x
  have h' := locGen_loc r (V := N.M) (N.frob (gen (frobToLoc φ r) (V := N.M) x))
  have heq := Eq.trans h h'
  set_option maxRecDepth 4096 in
    exact heq
end ScalarChange

section ScalarChange
variable {R S C A : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing A]
variable {r : R} {s : S} {φ : R →+* R} {ψ : S →+* S}
private lemma comm_gen {V W : WeakFrobMod φ r} (g : V ⟶ W) (x : V.M) :
    W.frob (gen (frobToLoc φ r) (g.hom x)) =
      (invert r).map g.hom (V.frob (gen (frobToLoc φ r) x)) :=
  ConcreteCategory.congr_hom g.comm (gen (frobToLoc φ r) x)
end ScalarChange

private lemma baseChange_iso {R S : Type u} [CommRing R] [CommRing S]
    {φ : R →+* R} {ψ : S →+* S} {r : R} {s : S} (f : R →+* S)
    (hf : f.comp φ = ψ.comp f) (he : f r = s) (N : WeakFrobMod φ r) [IsIso N.frob] :
    IsIso (((WeakFrobMod.baseChange f hf he).obj N).frob) := by
  change IsIso ((baseChangeFrobIso f hf he).hom.app N.M ≫
    (extSc (locHom f he)).map N.frob ≫ (baseChangeInvertIso f he).hom.app N.M)
  infer_instance

theorem frobTuple_baseChange (D : FrobData d T) (h : Core d T) (N : WeakFrobMod D.φB d)
    (hr : IsReflexiveFrob d D.φB N) : IsFrobTuple D ((baseChangeFrob D).obj N) := by
  have hT := tuple_baseChange h N.M hr.1
  let := hr.2.2
  exact ⟨hT, ⟨hT.1.1, baseChange_iso (toLoc d) D.toLoc_comp rfl N⟩,
    fun i => ⟨(hT.2 i).1, baseChange_iso _ (D.algebraMap_comp i) rfl N⟩⟩

theorem etEval_frob_comm (D : FrobData d T) (h : Core d T) (X : FrobTuple D) :
    let Y := (baseChangeFrob D).obj (frobObject D h X)
    let g := etEval (underlying X).obj
    (frobPullbackInvert D.φet (toLoc d d)).map g ≫ X.obj.et.frob =
      Y.et.frob ≫ (invert (toLoc d d)).map g := by
  let e := toLoc d d
  apply double_ext (toLoc d) (frobToLoc D.φet e)
  intro x
  let N := frobObject D h X
  let g := etEval (underlying X).obj
  have h₁ := congrArg (fun v : X.obj.et.M => X.obj.et.frob (gen (frobToLoc D.φet e) v))
    (etEval_gen (underlying X).obj x)
  have h₂ := congrArg (fun v : X.obj.et.M => gen (toLoc e) v) (structure_gen D h X x)
  refine h₁.trans ((etValue_unit D X.obj _).symm.trans (h₂.symm.trans ?_))
  have hloc := localized_frob_gen D.toLoc_comp N x
  have hmap := congrArg (fun z => (invert e).map g z) hloc.symm
  set_option maxRecDepth 4096 in
    exact hmap

/-- Localizing at the distinguished element reflects the Frobenius equation:
the equation itself already takes values in the localized module. -/
private lemma reflect_loc_comm {R : Type u} [CommRing R] {r : R} {φ : R →+* R}
    {ψ : Localization.Away r →+* Localization.Away r}
    (hf : (toLoc r).comp φ = ψ.comp (toLoc r)) {V W : WeakFrobMod φ r} (g : V.M ⟶ W.M)
    (a : (WeakFrobMod.baseChange (toLoc r) hf rfl).obj V ⟶
      (WeakFrobMod.baseChange (toLoc r) hf rfl).obj W)
    (ha : a.hom = (invert r).map g) :
    (frobPullbackInvert φ r).map g ≫ W.frob = V.frob ≫ (invert r).map g := by
  let e := toLoc r r
  have := unit_invert_isIso e (IsLocalization.Away.algebraMap_isUnit r) ((invert r).obj W.M)
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  apply (ConcreteCategory.bijective_of_isIso (toInvert e ((invert r).obj W.M))).1
  have c := comm_gen a (gen (toLoc r) x)
  rw [ha] at c
  have hw := localized_frob_gen hf W (g x)
  have hv := localized_frob_gen hf V x
  have hmap := congrArg (fun z => (invert e).map ((invert r).map g) z) hv
  set_option maxRecDepth 4096 in
    exact (hw.symm.trans c).trans hmap

private lemma inv_comm {R : Type u} [CommRing R] {φ : R →+* R} {r : R}
    {X Y : WeakFrobMod φ r} (f : X ⟶ Y) [IsIso f.hom] :
    (frobPullbackInvert φ r).map (inv f.hom) ≫ X.frob = Y.frob ≫ (invert r).map (inv f.hom) := by
  rw [Functor.map_inv, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
  exact f.comm.symm

private lemma iso_of_linear_iso {R : Type u} [CommRing R] {r : R} {φ : R →+* R}
    {V W : WeakFrobMod φ r} (f : V ⟶ W) [IsIso f.hom] : IsIso f := by
  exact ⟨⟨⟨inv f.hom, inv_comm f⟩, WeakFrobMod.hom_ext (IsIso.hom_inv_id f.hom),
    WeakFrobMod.hom_ext (IsIso.inv_hom_id f.hom)⟩⟩

theorem locEval_frob_comm (D : FrobData d T) (h : Core d T) (X : FrobTuple D) (i : ι) :
    let Y := (baseChangeFrob D).obj (frobObject D h X)
    let g := locEval h (underlying X) i
    let e := algebraMap B (T i) d
    (frobPullbackInvert (D.φT i) e).map g ≫ (X.obj.loc i).frob =
      (Y.loc i).frob ≫ (invert e).map g := by
  let N := frobObject D h X
  let Y := (baseChangeFrob D).obj N
  obtain ⟨gY, hgY⟩ : ∃ g : (etBaseChange D i).obj Y.et ⟶ (locBaseChange D i).obj (Y.loc i),
      g.hom = (Y.glue i).hom.hom := ⟨(Y.glue i).hom, rfl⟩
  obtain ⟨gX, hgX⟩ : ∃ g : (etBaseChange D i).obj X.obj.et ⟶
      (locBaseChange D i).obj (X.obj.loc i), g.hom = (X.obj.glue i).hom.hom :=
    ⟨(X.obj.glue i).hom, rfl⟩
  let e : Y.et ⟶ X.obj.et := ⟨etEval (underlying X).obj, etEval_frob_comm D h X⟩
  let b := (etBaseChange D i).map e ≫ gX
  have : IsIso gY.hom := by
    rw [hgY]
    exact ⟨_, congrArg WeakFrobMod.Hom.hom (Y.glue i).hom_inv_id,
      congrArg WeakFrobMod.Hom.hom (Y.glue i).inv_hom_id⟩
  have := iso_of_linear_iso gY
  apply reflect_loc_comm (D.locMap_comp i) _ (inv gY ≫ b)
  apply (cancel_epi gY.hom).1
  have c := congrArg WeakFrobMod.Hom.hom (IsIso.hom_inv_id_assoc gY b)
  refine c.trans ?_
  change (extSc (etMap d T i)).map (etEval (underlying X).obj) ≫ gX.hom =
    gY.hom ≫ (extSc (locMap d T i)).map (locEval h (underlying X) i)
  rw [hgX, hgY]
  exact eval_comm h (underlying X) i

def frobEval (D : FrobData d T) (h : Core d T) (X : FrobTuple D) :
    (baseChangeFrob D).obj ((weakFrobFunctor D h).obj X) ⟶ X.obj :=
  ⟨⟨etEval (underlying X).obj, etEval_frob_comm D h X⟩,
   fun i => ⟨locEval h (underlying X) i, locEval_frob_comm D h X i⟩,
   fun i => WeakFrobMod.hom_ext (eval_comm h (underlying X) i)⟩

private lemma tupleIso {D : FrobData d T} {X Y : WeakFrobTuple D} (f : X ⟶ Y)
    [IsIso f.et.hom] [∀ i, IsIso (f.loc i).hom] : IsIso f := by
  refine ⟨⟨⟨⟨inv f.et.hom, inv_comm f.et⟩, fun i => ⟨inv (f.loc i).hom, inv_comm (f.loc i)⟩,
    fun i => ?_⟩, ?_, ?_⟩⟩
  · have hg : (⟨inv f.et.hom, inv_comm f.et⟩ : Y.et ⟶ X.et) ≫ f.et = 𝟙 _ :=
      WeakFrobMod.hom_ext (IsIso.inv_hom_id f.et.hom)
    have hh : f.loc i ≫ (⟨inv (f.loc i).hom, inv_comm (f.loc i)⟩ : Y.loc i ⟶ X.loc i) = 𝟙 _ :=
      WeakFrobMod.hom_ext (IsIso.hom_inv_id (f.loc i).hom)
    calc etBaseChangeMap D i ⟨inv f.et.hom, inv_comm f.et⟩ ≫ (X.glue i).hom
        = etBaseChangeMap D i ⟨inv f.et.hom, inv_comm f.et⟩ ≫ (X.glue i).hom ≫
            locBaseChangeMap D i (f.loc i ≫ ⟨inv (f.loc i).hom, inv_comm (f.loc i)⟩) := by
          rw [hh, locBaseChangeMap_id, Category.comp_id]
      _ = etBaseChangeMap D i (⟨inv f.et.hom, inv_comm f.et⟩ ≫ f.et) ≫ (Y.glue i).hom ≫
            locBaseChangeMap D i ⟨inv (f.loc i).hom, inv_comm (f.loc i)⟩ := by
          rw [locBaseChangeMap_comp, ← Category.assoc (X.glue i).hom, ← f.comm i,
            etBaseChangeMap_comp]
          simp only [Category.assoc]
      _ = (Y.glue i).hom ≫ locBaseChangeMap D i ⟨inv (f.loc i).hom, inv_comm (f.loc i)⟩ := by
          rw [hg, etBaseChangeMap_id, Category.id_comp]
  · exact WeakFrobTuple.hom_ext (WeakFrobMod.hom_ext (IsIso.hom_inv_id f.et.hom))
      (fun i => WeakFrobMod.hom_ext (IsIso.hom_inv_id (f.loc i).hom))
  · exact WeakFrobTuple.hom_ext (WeakFrobMod.hom_ext (IsIso.inv_hom_id f.et.hom))
      (fun i => WeakFrobMod.hom_ext (IsIso.inv_hom_id (f.loc i).hom))

theorem frobEval_isIso (D : FrobData d T) (h : Core d T) (X : FrobTuple D) :
    IsIso (frobEval D h X) := by
  let := h.finiteIndex
  let : IsIso (frobEval D h X).et.hom := etEval_isIso (underlying X).obj
  let : ∀ i, IsIso ((frobEval D h X).loc i).hom := locEval_isIso h (underlying X)
  exact tupleIso _

theorem frobEval_natural (D : FrobData d T) (h : Core d T) {X Y : FrobTuple D} (f : X ⟶ Y) :
    (baseChangeFrob D).map ((weakFrobFunctor D h).map f) ≫ frobEval D h Y =
      frobEval D h X ≫ f.hom := by
  have e := eval_natural h (X := underlying X) (Y := underlying Y) (ObjectProperty.homMk (forgetArrow f.hom))
  exact WeakFrobTuple.hom_ext (WeakFrobMod.hom_ext (congrArg WeakTuple.Hom.et e))
    (fun i => WeakFrobMod.hom_ext (congrArg (fun g => g.loc i) e))

/-- A natural isomorphism out of `P.lift F hF ⋙ P.ι ⋙ G`, from components on `G.obj (F.obj X)`.
Stating `frobEta` through this keeps Lean's kernel from unfolding `baseChangeFrob`. -/
def liftCompIso {C E K : Type*} [Category C] [Category E] [Category K]
    (P : ObjectProperty E) (F : C ⥤ E) (hF : ∀ X, P (F.obj X)) (G : E ⥤ K) (H : C ⥤ K)
    (e : ∀ X, G.obj (F.obj X) ⟶ H.obj X) (he : ∀ X, IsIso (e X))
    (nat : ∀ {X Y} (f : X ⟶ Y), G.map (F.map f) ≫ e Y = e X ≫ H.map f) :
    P.lift F hF ⋙ P.ι ⋙ G ≅ H :=
  NatIso.ofComponents (fun X => @asIso _ _ _ _ (e X) (he X)) (fun f => nat f)

def frobEta (D : FrobData d T) (h : Core d T) (hf : FrobFacts D) :
    frobFunctor D h hf ⋙ (IsReflexiveFrob d D.φB).ι ⋙ baseChangeFrob D ≅ (IsFrobTuple D).ι :=
  liftCompIso (IsReflexiveFrob d D.φB) (weakFrobFunctor D h)
    (fun X => ⟨reflexive_intersection h (underlying X), strong_frobObject D h hf X⟩)
    (baseChangeFrob D) (IsFrobTuple D).ι (frobEval D h) (frobEval_isIso D h)
    (fun f => frobEval_natural D h f)

/-- Construct a comparison for a composite by giving its evaluations on the two functors. -/
private def compEvalIso {C E K : Type*} [Category C] [Category E] [Category K]
    (P : ObjectProperty E) (F : C ⥤ E) (hF : ∀ X, P (F.obj X)) (G : E ⥤ K) (H : C ⥤ K) (e : ∀ X, G.obj (F.obj X) ⟶ H.obj X)
    (he : ∀ X, IsIso (e X))
    (nat : ∀ {X Y} (f : X ⟶ Y), G.map (F.map f) ≫ e Y = e X ≫ H.map f) :
    P.lift F hF ⋙ P.ι ⋙ G ≅ H :=
  NatIso.ofComponents (fun X => @asIso _ _ _ _ (e X) (he X)) (fun f => nat f)

/-- Frobenius η assembled before lifting the intersection into the full subcategory. -/
def frobEta' (D : FrobData d T) (h : Core d T) (hf : FrobFacts D) :
    frobFunctor D h hf ⋙ (IsReflexiveFrob d D.φB).ι ⋙ baseChangeFrob D ≅ (IsFrobTuple D).ι :=
  compEvalIso (IsReflexiveFrob d D.φB) (weakFrobFunctor D h)
    (fun X => ⟨reflexive_intersection h (underlying X), strong_frobObject D h hf X⟩)
    (baseChangeFrob D) (IsFrobTuple D).ι
    (frobEval D h) (frobEval_isIso D h) (fun f => frobEval_natural D h f)

theorem frob_full (D : FrobData d T) (h : Core d T) (hf : FrobFacts D) :
    (frobFunctor D h hf).Full := by
  refine ⟨fun {X Y} f => ?_⟩
  let eX := frobEval D h X
  let eY := frobEval D h Y
  have : IsIso eX := frobEval_isIso D h X
  let a : X.obj ⟶ Y.obj := inv eX ≫ (baseChangeFrob D).map f.hom ≫ eY
  refine ⟨ObjectProperty.homMk a, ObjectProperty.hom_ext _ (WeakFrobMod.hom_ext ?_)⟩
  have hinv : ∀ z, (inv eX).et.hom (etEval (underlying X).obj z) = z := by
    intro z
    exact ConcreteCategory.congr_hom
      (congrArg (fun g => g.et.hom) (IsIso.hom_inv_id eX)) z
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change etEval (underlying Y).obj ((extSc (toLoc d)).map f.hom.hom
    ((inv eX).et.hom (inclusion (underlying X).obj x))) = inclusion (underlying Y).obj (f.hom.hom x)
  rw [← etEval_gen (underlying X).obj x, hinv]
  exact etEval_gen (underlying Y).obj (f.hom.hom x)

theorem frob_faithful (D : FrobData d T) (h : Core d T) (hf : FrobFacts D) :
    (frobFunctor D h hf).Faithful := by
  exact Functor.Faithful.of_comp_iso (frobEta' D h hf)

theorem frob_range (D : FrobData d T) (h : Core d T) (hf : FrobFacts D) (X : FrobTuple D) :
    Function.Injective (toInvert d ((frobFunctor D h hf).obj X).obj.M ≫
      (res (toLoc d)).map ((frobEta D h hf).hom.app X).et.hom).hom ∧
    Set.range (toInvert d ((frobFunctor D h hf).obj X).obj.M ≫
      (res (toLoc d)).map ((frobEta D h hf).hom.app X).et.hom).hom =
        intersectionSet d T X.obj.toWeakTuple := linear_range h (underlying X)

open scoped ChangeOfRings in
private lemma inOverlap_smul (X : WeakTuple d T) (i : ι) (s : Localization.Away d) (z : X.et) :
    inOverlap X i (s • z) = etMap d T i s • inOverlap X i z := by
  change (X.glue i).hom.hom ((unitMap (etMap d T i) X.et).hom (s • z)) = _
  rw [LinearMap.map_smul]
  exact (X.glue i).hom.hom.map_smul (etMap d T i s) _

open scoped ChangeOfRings in
private lemma etMap_dUnit_zpow (i : ι) (j : ℤ) :
    etMap d T i ((dUnit d ^ j : (Localization.Away d)ˣ) : Localization.Away d) =
      ((dUnit (algebraMap B (T i) d) ^ j : (TInvD d T i)ˣ) : TInvD d T i) := by
  have h1 : Units.map (etMap d T i).toMonoidHom (dUnit d) = dUnit (algebraMap B (T i) d) :=
    Units.ext (etMap_d d T i)
  change ((Units.map (etMap d T i).toMonoidHom (dUnit d ^ j) : (TInvD d T i)ˣ) : TInvD d T i) = _
  rw [map_zpow, h1]

open scoped ChangeOfRings in
private lemma map_inv_smul_map_smul {R R' N : Type*} [CommRing R] [CommRing R'] [AddCommGroup N]
    [Module R' N] (g : R →+* R') (c : Rˣ) (w : N) :
    g ((c⁻¹ : Rˣ) : R) • (g (c : R) • w) = w := by
  rw [smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]

open scoped ChangeOfRings in
private lemma unit_smul_inv_smul {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (c : Rˣ) (w : N) : (c : R) • ((c⁻¹ : Rˣ) : R) • w = w := by
  rw [smul_smul, Units.mul_inv, one_smul]

open scoped ChangeOfRings in
private lemma mem_of_eq' {α S : Type*} [SetLike S α] {s : S} {x y : α} (h : x = y) (hy : y ∈ s) :
    x ∈ s := h ▸ hy

open scoped ChangeOfRings in
private lemma extendScalarsComp_inv_one_tmul {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (V : ModuleCat.{u} R₁) (v : V) :
    (ModuleCat.extendScalarsComp f₁₂ f₂₃).inv.app V
        ((1 : R₃) ⊗ₜ[R₂,f₂₃] ((1 : R₂) ⊗ₜ[R₁,f₁₂] v)) = (1 : R₃) ⊗ₜ[R₁,f₂₃.comp f₁₂] v := by
  have h := ModuleCat.extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ V v
  refine (congrArg ((ModuleCat.extendScalarsComp f₁₂ f₂₃).inv.app V) h.symm).trans ?_
  exact ConcreteCategory.congr_hom
    ((ModuleCat.extendScalarsComp f₁₂ f₂₃).hom_inv_id_app V) _

open scoped ChangeOfRings in
private lemma pullComparison_unit {R C : Type u} [CommRing R] [CommRing C] {φ : R →+* R}
    {ψ : C →+* C} (f : R →+* C) (sq : f.comp φ = ψ.comp f) (V : ModuleCat.{u} C) (v : V) :
    pullComparison f sq V (unitMap φ ((res f).obj V) v) = (unitMap ψ V v : (extSc ψ).obj V) := by
  show ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ (pullComparison f sq V)) v = _
  rw [pullComparison, Equiv.apply_symm_apply]
  rfl

section UnitAction
variable {R : Type u} [CommRing R] {φ : R →+* R} {e : R}
open scoped ChangeOfRings in
/-- Linearize the Frobenius value when the distinguished element is already a unit. -/
private def unitLin (he : IsUnit e) (V : WeakFrobMod φ e) : (extSc φ).obj V.M ⟶ V.M :=
  let := unit_invert_isIso e he V.M
  toInvert e ((extSc φ).obj V.M) ≫ (res (toLoc e)).map
    ((ModuleCat.extendScalarsComp φ (toLoc e)).inv.app V.M ≫ V.frob) ≫ inv (toInvert e V.M)
end UnitAction

section UnitAction
variable {R : Type u} [CommRing R] {φ : R →+* R} {e : R}
open scoped ChangeOfRings in
private lemma unitLin_unit (he : IsUnit e) (V : WeakFrobMod φ e) (v : V.M) :
    toInvert e V.M (unitLin he V (unitMap φ V.M v)) =
      V.frob (unitMap (frobToLoc φ e) V.M v) := by
  have hi := unit_invert_isIso e he V.M
  let w := (ModuleCat.extendScalarsComp φ (toLoc e)).inv.app V.M
    (unitMap (toLoc e) _ (unitMap φ V.M v))
  exact (ModuleCat.hom_inv_apply (asIso (toInvert e V.M)) (V.frob w)).trans
    (congrArg V.frob (extendScalarsComp_inv_one_tmul φ (toLoc e) V.M v))
end UnitAction

section UnitAction
variable {R : Type u} [CommRing R] {φ : R →+* R} {e : R}
open scoped ChangeOfRings in
private lemma unitLin_isIso (he : IsUnit e) (V : WeakFrobMod φ e) (hF : IsIso V.frob) :
    IsIso (unitLin he V) := by
  have h₁ := unit_invert_isIso e he V.M
  have h₂ := unit_invert_isIso e he ((extSc φ).obj V.M)
  unfold unitLin
  infer_instance
end UnitAction

open scoped ChangeOfRings in
private abbrev etLin (D : FrobData d T) (X : FrobTuple D) :=
  unitLin (IsLocalization.Away.algebraMap_isUnit d) X.obj.et

open scoped ChangeOfRings in
private lemma etLin_unit (D : FrobData d T) (X : FrobTuple D) (x : X.obj.et.M) :
    etLin D X (unitMap D.φet _ x) = etFrobValue D X.obj x := by
  have hi := unit_invert_isIso (toLoc d d) (IsLocalization.Away.algebraMap_isUnit d) X.obj.et.M
  apply (ConcreteCategory.bijective_of_isIso (toInvert (toLoc d d) X.obj.et.M)).1
  exact (unitLin_unit _ X.obj.et x).trans
    (ModuleCat.hom_inv_apply (asIso (toInvert (toLoc d d) X.obj.et.M)) _).symm

open scoped ChangeOfRings in
/-- The explicit linearized étale action `φ_B^* E → E`. -/
private def pullActionAux (D : FrobData d T) (X : FrobTuple D) :
    (extSc D.φB).obj (etRes (underlying X).obj) ⟶ etRes (underlying X).obj :=
  pullComparison (toLoc d) D.toLoc_comp X.obj.et.M ≫ (res (toLoc d)).map (etLin D X)

open scoped ChangeOfRings in
private lemma pullActionAux_unit (D : FrobData d T) (X : FrobTuple D)
    (x : etRes (underlying X).obj) :
    pullActionAux D X (unitMap D.φB _ x) = etFrobValue D X.obj x := by
  have h1 := pullComparison_unit (toLoc d) D.toLoc_comp X.obj.et.M x
  exact (congrArg (etLin D X) h1).trans (etLin_unit D X x)

open scoped ChangeOfRings in
theorem exists_pullAction (D : FrobData d T) (X : FrobTuple D) :
    ∃ f : (extSc D.φB).obj (etRes (underlying X).obj) ⟶ etRes (underlying X).obj,
      ∀ x : etRes (underlying X).obj, f (unitMap D.φB _ x) = etFrobValue D X.obj x := by
  exact ⟨pullActionAux D X, pullActionAux_unit D X⟩

def pullAction (D : FrobData d T) (X : FrobTuple D) := (exists_pullAction D X).choose

open scoped ChangeOfRings in
theorem pullAction_isIso (D : FrobData d T) (hf : FrobFacts D) (X : FrobTuple D) :
    IsIso (pullAction D X) := by
  have heq : pullAction D X = pullActionAux D X := ModuleCat.ExtendScalars.hom_ext fun m =>
    ((PrimitivePurity.Proof.exists_pullAction D X).choose_spec m).trans
      (pullActionAux_unit D X m).symm
  rw [heq]
  have hcomp := etPull_isIso D hf X.obj.et.M
  have hlin : IsIso (etLin D X) := unitLin_isIso _ _ X.property.2.1.2
  exact IsIso.comp_isIso' hcomp (Functor.map_isIso (res (toLoc d)) (etLin D X))

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
open scoped ChangeOfRings in
private abbrev tensorUnit (f : R →+* S) {N : ModuleCat.{u} R} (x : N) : (extSc f).obj N :=
  unitMap f N x
end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
open scoped ChangeOfRings in
private lemma tensorUnit_cast {f g : R →+* V} (h : f = g) {N : ModuleCat.{u} R} (x : N) :
    (eqToIso (congrArg (fun k : R →+* V => extSc k) h)).hom.app N (tensorUnit f x) =
      tensorUnit g x := by subst g; rfl

-- The iterated base-change comparisons send nested unit tensors to nested unit tensors.
end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
open scoped ChangeOfRings in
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
open scoped ChangeOfRings in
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
end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
variable {φ : R →+* R} {ψ : S →+* S} {r : R} {e : S}
open scoped ChangeOfRings in
private lemma baseChange_integral_value (f : R →+* S) (sq : f.comp φ = ψ.comp f) (he : f r = e)
    (N : WeakFrobMod φ r) (x z : N.M)
    (hz : N.frob (tensorUnit (frobToLoc φ r) x) = tensorUnit (toLoc r) z) :
    ((WeakFrobMod.baseChange f sq he).obj N).frob
        (tensorUnit (frobToLoc ψ e) (tensorUnit f x)) = tensorUnit (toLoc e) (tensorUnit f z) := by
  refine (baseChange_value f sq he N x).trans ?_
  rw [hz]
  exact changePath_unit _ _ _ _ (locHom_comp_toLoc f he) z
end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
variable {φ : R →+* R} {ψ : S →+* S} {r : R} {e : S}
open scoped ChangeOfRings in
private lemma locHom_toLoc (r : R) :
    locHom (toLoc r) (show toLoc r r = toLoc r r from rfl) = toLoc (toLoc r r) :=
  IsLocalization.ringHom_ext (Submonoid.powers r) (locHom_comp_toLoc (toLoc r) rfl)

-- The second inversion is at a unit.  On an arbitrary fraction the invert
-- comparison after localization is the second localization unit.
end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
variable {φ : R →+* R} {ψ : S →+* S} {r : R} {e : S}
open scoped ChangeOfRings in
private lemma twiceInvert_value (r : R) (N : ModuleCat.{u} R) (w : (invert r).obj N) :
    (baseChangeInvertIso (toLoc r) (show toLoc r r = toLoc r r from rfl)).hom.app N
        (tensorUnit (locHom (toLoc r) rfl) w) = tensorUnit (toLoc (toLoc r r)) w := by
  let l := locHom (toLoc r) (show toLoc r r = toLoc r r from rfl)
  let β := (baseChangeInvertIso (toLoc r) (show toLoc r r = toLoc r r from rfl)).hom.app N
  let target := (invert (toLoc r r)).obj ((invert r).obj N)
  have transport {k k' : Localization.Away r →+* Localization.Away (toLoc r r)}
      (hk : k = k') : ∃ c : (res k).obj target ⟶ (res k').obj target, ∀ v, c v = (v : target) := by
    subst k'
    exact ⟨𝟙 _, fun _ => rfl⟩
  obtain ⟨c, hc⟩ := transport (locHom_toLoc r)
  let G := unitMap l _ ≫ (res l).map β ≫ c
  have hG : G = toInvert (toLoc r r) ((invert r).obj N) := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    exact (hc _).trans (changePath_unit _ _ _ _ (locHom_comp_toLoc (toLoc r) rfl) x)
  exact (hc _).symm.trans (ConcreteCategory.congr_hom hG w)
end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
variable {φ : R →+* R} {ψ : S →+* S} {r : R} {e : S}
open scoped ChangeOfRings in
private lemma unitLin_naturality (he : IsUnit e) {N N' : WeakFrobMod ψ e} (g : N ⟶ N') (z : N.M) :
    unitLin he N' (tensorUnit ψ (g.hom z)) = g.hom (unitLin he N (tensorUnit ψ z)) := by
  have hi := unit_invert_isIso e he N'.M
  apply (ConcreteCategory.bijective_of_isIso (toInvert e N'.M)).1
  refine (unitLin_unit he N' _).trans ?_
  have hcomm := ConcreteCategory.congr_hom g.comm (tensorUnit (frobToLoc ψ e) z)
  exact hcomm.trans (congrArg ((invert e).map g.hom) (unitLin_unit he N z).symm)
end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
variable {φ : R →+* R} {ψ : S →+* S} {r : R} {e : S}
open scoped ChangeOfRings in
private lemma unitLin_eq_of_value (he : IsUnit e) (N : WeakFrobMod ψ e) (x z : N.M)
    (hz : N.frob (tensorUnit (frobToLoc ψ e) x) = tensorUnit (toLoc e) z) :
    unitLin he N (tensorUnit ψ x) = z := by
  have hi := unit_invert_isIso e he N.M
  exact (ConcreteCategory.bijective_of_isIso (toInvert e N.M)).1 ((unitLin_unit he N x).trans hz)
end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
variable {φ : R →+* R} {ψ : S →+* S} {r : R} {e : S}
open scoped ChangeOfRings in
private lemma unitLin_baseChange (f : R →+* S) (sq : f.comp φ = ψ.comp f) (he : f r = e)
    (hr : IsUnit r) (hu : IsUnit e) (N : WeakFrobMod φ r) (x : N.M) :
    unitLin hu ((WeakFrobMod.baseChange f sq he).obj N) (tensorUnit ψ (tensorUnit f x)) =
      tensorUnit f (unitLin hr N (tensorUnit φ x)) := by
  apply unitLin_eq_of_value hu ((WeakFrobMod.baseChange f sq he).obj N)
  exact baseChange_integral_value f sq he N x _ (unitLin_unit hr N x).symm
end BaseChangeValues

section BaseChangeValues
variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]
variable {φ : R →+* R} {ψ : S →+* S} {r : R} {e : S}
open scoped ChangeOfRings in
private lemma baseChange_frob_isIso (f : R →+* S) (sq : f.comp φ = ψ.comp f) (he : f r = e)
    (N : WeakFrobMod φ r) (hN : IsIso N.frob) : IsIso ((WeakFrobMod.baseChange f sq he).obj N).frob :=
  IsIso.comp_isIso' ((baseChangeFrobIso f sq he).app N.M).isIso_hom
    (IsIso.comp_isIso' (Functor.map_isIso (extSc (locHom f he)) N.frob)
      ((baseChangeInvertIso f he).app N.M).isIso_hom)
end BaseChangeValues

open scoped ChangeOfRings in
/-- The intrinsic linearized Frobenius on the localization of the completed lattice. -/
private def localAction (D : FrobData d T) (X : FrobTuple D) (i : ι) :
    (extSc (D.φT i)).obj (ambient (underlying X).obj i) ⟶ ambient (underlying X).obj i :=
  pullComparison (locMap d T i) (D.locMap_comp i) ((invert _).obj (X.obj.loc i).M) ≫
    (res (locMap d T i)).map
      (unitLin (IsLocalization.Away.algebraMap_isUnit (S := TInvD d T i) (algebraMap B (T i) d)) ((locBaseChange D i).obj (X.obj.loc i)))

open scoped ChangeOfRings in
private lemma localAction_unit (D : FrobData d T) (X : FrobTuple D) (i : ι)
    (v : ambient (underlying X).obj i) :
    localAction D X i (tensorUnit (D.φT i) v) =
      unitLin (IsLocalization.Away.algebraMap_isUnit (S := TInvD d T i) (algebraMap B (T i) d)) ((locBaseChange D i).obj (X.obj.loc i))
        (tensorUnit (D.φTet i) (N := (invert _).obj (X.obj.loc i).M) v) :=
  congrArg (unitLin (IsLocalization.Away.algebraMap_isUnit (S := TInvD d T i) (algebraMap B (T i) d))
      ((locBaseChange D i).obj (X.obj.loc i)))
    (pullComparison_unit (locMap d T i) (D.locMap_comp i) ((invert _).obj (X.obj.loc i).M) v)

open scoped ChangeOfRings in
set_option maxRecDepth 2048 in
private lemma localized_frob_value {R : Type u} [CommRing R] (r : R) (φ : R →+* R)
    (ψ : Localization.Away r →+* Localization.Away r) (sq : (toLoc r).comp φ = ψ.comp (toLoc r))
    (N : WeakFrobMod φ r) (x : N.M) :
    ((WeakFrobMod.baseChange (toLoc r) sq rfl).obj N).frob
        (tensorUnit (frobToLoc ψ (toLoc r r)) (tensorUnit (toLoc r) x)) =
      tensorUnit (toLoc (toLoc r r)) (N.frob (tensorUnit (frobToLoc φ r) x)) := by
  have hF := baseChange_value (toLoc r) sq rfl N x
  have hL := twiceInvert_value r N.M (N.frob (tensorUnit (frobToLoc φ r) x))
  exact hF.trans hL

open scoped ChangeOfRings in
set_option maxRecDepth 2048 in
private lemma localAction_integral (D : FrobData d T) (X : FrobTuple D) (i : ι)
    (v : (X.obj.loc i).M) :
    localAction D X i (tensorUnit (D.φT i) (toInvert _ (X.obj.loc i).M v)) =
      (X.obj.loc i).frob (tensorUnit (frobToLoc (D.φT i) _) v) := by
  let r := algebraMap B (T i) d
  have hu : IsUnit (toLoc r r) := IsLocalization.Away.algebraMap_isUnit r
  refine (localAction_unit D X i _).trans ?_
  apply unitLin_eq_of_value hu ((locBaseChange D i).obj (X.obj.loc i))
  exact localized_frob_value r (D.φT i) (D.φTet i) (D.locMap_comp i) (X.obj.loc i) v

open scoped ChangeOfRings in
set_option maxRecDepth 2048 in
private lemma localAction_overlap (D : FrobData d T) (X : FrobTuple D) (i : ι)
    (x : etRes (underlying X).obj) :
    localAction D X i (tensorUnit (D.φT i) (inOverlap (underlying X).obj i x :
        ambient (underlying X).obj i)) =
      inOverlap (underlying X).obj i (etFrobValue D X.obj x) := by
  obtain ⟨g, hg⟩ : ∃ g : (etBaseChange D i).obj X.obj.et ⟶
      (locBaseChange D i).obj (X.obj.loc i), g.hom = (X.obj.glue i).hom.hom :=
    ⟨(X.obj.glue i).hom, rfl⟩
  have hu : IsUnit (locMap d T i (algebraMap B (T i) d)) :=
    IsLocalization.Away.algebraMap_isUnit (S := TInvD d T i) (algebraMap B (T i) d)
  have hn := unitLin_naturality hu g (tensorUnit (etMap d T i) (N := X.obj.et.M) x)
  rw [hg] at hn
  have hb := unitLin_baseChange (etMap d T i) (D.etMap_comp i) (etMap_d d T i)
    (IsLocalization.Away.algebraMap_isUnit d) hu X.obj.et x
  refine (localAction_unit D X i (inOverlap (underlying X).obj i x)).trans ?_
  refine hn.trans ?_
  refine (congrArg (X.obj.glue i).hom.hom hb).trans ?_
  exact congrArg (fun z : X.obj.et.M => inOverlap (underlying X).obj i z) (etLin_unit D X x)

open scoped ChangeOfRings in
private lemma localAction_isIso (D : FrobData d T) (hf : FrobFacts D) (X : FrobTuple D) (i : ι) :
    IsIso (localAction D X i) := by
  let r := algebraMap B (T i) d
  have hrad : D.φB d ∈ (Ideal.span {d}).radical := by
    rw [← hf.radicals d]
    exact Ideal.le_radical (Ideal.mem_span_singleton_self (D.φB d))
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  have hd : r ∣ (D.φT i r)^n := by
    have hmap := map_dvd (algebraMap B (T i)) (Ideal.mem_span_singleton.mp hn)
    rw [map_pow, show algebraMap B (T i) (D.φB d) = D.φT i r from
      DFunLike.congr_fun (D.algebraMap_comp i) d] at hmap
    exact hmap
  have hp (s : Submonoid.powers r) : ∃ k : ℕ, (s : T i) ∣ (D.φT i s)^k := by
    obtain ⟨_, k, rfl⟩ := s
    exact ⟨n, by simpa only [map_pow, ← pow_mul, Nat.mul_comm n k] using pow_dvd_pow_of_dvd hd k⟩
  have hc := pullComparison_localization (Submonoid.powers r) (D.φT i) (D.φTet i)
    (D.locMap_comp i) hp ((invert r).obj (X.obj.loc i).M)
  have hF := baseChange_frob_isIso (toLoc r) (D.locMap_comp i) rfl (X.obj.loc i)
    (X.property.2.2 i).2
  have hl := unitLin_isIso (IsLocalization.Away.algebraMap_isUnit r)
    ((locBaseChange D i).obj (X.obj.loc i)) hF
  exact IsIso.comp_isIso' hc (@Functor.map_isIso _ _ _ _ _ _ (res (toLoc r)) _ hl)

open scoped ChangeOfRings in
private lemma span_unit_eq_top {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (V : ModuleCat.{u} R) :
    @Submodule.span S ((extSc f).obj V) _ _ _ (Set.range (unitMap f V)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul s v =>
    change S at s
    have hs := ModuleCat.ExtendScalars.smul_tmul f s (1 : S) v
    rw [mul_one] at hs
    exact mem_of_eq' hs.symm (Submodule.smul_mem _ (s : S) (Submodule.subset_span ⟨v, rfl⟩))
  | add x y hx hy => exact add_mem hx hy

open scoped ChangeOfRings in
private lemma pullAction_unit (D : FrobData d T) (X : FrobTuple D)
    (x : etRes (underlying X).obj) :
    pullAction D X (unitMap D.φB _ x) = etFrobValue D X.obj x :=
  (PrimitivePurity.Proof.exists_pullAction D X).choose_spec x

open scoped ChangeOfRings in
private def pullToAmbient (D : FrobData d T) (Y : WeakTuple d T) (i : ι) :
    (extSc D.φB).obj (etRes Y) ⟶ (res (algebraMap B (T i))).obj
      ((extSc (D.φT i)).obj (ambient Y i)) :=
  (extSc D.φB).map (overlapMap Y i) ≫
    pullComparison (algebraMap B (T i)) (D.algebraMap_comp i) (ambient Y i)

open scoped ChangeOfRings in
private lemma pullToAmbient_unit (D : FrobData d T) (Y : WeakTuple d T) (i : ι) (x : etRes Y) :
    pullToAmbient D Y i (tensorUnit D.φB x) =
      tensorUnit (D.φT i) (inOverlap Y i x : ambient Y i) :=
  pullComparison_unit (algebraMap B (T i)) (D.algebraMap_comp i) (ambient Y i) (overlapMap Y i x)

open scoped ChangeOfRings in
private lemma pullToAmbient_defect (D : FrobData d T) (Y : WeakTuple d T) (i : ι) :
    (extSc D.φB).map (defectArrow Y i) ≫
        pullComparison (algebraMap B (T i)) (D.algebraMap_comp i) (defect Y i) =
      pullToAmbient D Y i ≫ (res (algebraMap B (T i))).map ((extSc (D.φT i)).map (toDefect Y i)) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact (pullComparison_unit (algebraMap B (T i)) (D.algebraMap_comp i) (defect Y i)
    (defectArrow Y i x)).trans
      (congrArg ((extSc (D.φT i)).map (toDefect Y i)) (pullToAmbient_unit D Y i x).symm)

open scoped ChangeOfRings in
private lemma restrict_map_apply {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {V W : ModuleCat.{u} S} (g : V ⟶ W) (x : (res f).obj V) : (res f).map g x = g x := rfl

open scoped ChangeOfRings in
private lemma overlapMap_apply (Y : WeakTuple d T) (i : ι) (x : etRes Y) :
    overlapMap Y i x = inOverlap Y i x := rfl

open scoped ChangeOfRings in
private lemma map_tensorUnit {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {V W : ModuleCat.{u} R} (g : V ⟶ W) (v : V) :
    (extSc f).map g (tensorUnit f v) = tensorUnit f (g v) := rfl

open scoped ChangeOfRings in
set_option maxRecDepth 2048 in
private lemma pullToAmbient_action (D : FrobData d T) (X : FrobTuple D) (i : ι) :
    pullToAmbient D (underlying X).obj i ≫ (res (algebraMap B (T i))).map (localAction D X i) =
      pullAction D X ≫ overlapMap (underlying X).obj i := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  refine (congrArg (localAction D X i) (pullToAmbient_unit D (underlying X).obj i x)).trans ?_
  refine (localAction_overlap D X i x).trans ?_
  exact congrArg (fun z => inOverlap (underlying X).obj i z) (pullAction_unit D X x).symm

open scoped ChangeOfRings in
private lemma range_eq_frobImage {R : Type u} [CommRing R] (φ : R →+* R) (r : R)
    (N : WeakFrobMod φ r) (F : (extSc φ).obj N.M ⟶ (res (toLoc r)).obj ((invert r).obj N.M))
    (hF : ∀ v : N.M, F (tensorUnit φ v) = N.frob (tensorUnit (frobToLoc φ r) v)) :
    LinearMap.range F.hom = frobImage φ r N := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← span_unit_eq_top φ N.M]
    apply Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 _)
    rintro _ ⟨v, rfl⟩
    change F (tensorUnit φ v) ∈ frobImage φ r N
    exact mem_of_eq' (hF v) (Submodule.subset_span ⟨v, rfl⟩)
  · apply Submodule.span_le.2
    rintro _ ⟨v, rfl⟩
    exact ⟨tensorUnit φ v, hF v⟩

open scoped ChangeOfRings in
set_option maxRecDepth 2048 in
private lemma localAction_range (D : FrobData d T) (X : FrobTuple D) (i : ι) :
    LinearMap.range (((extSc (D.φT i)).map (toInvert _ (X.obj.loc i).M) ≫ localAction D X i).hom) =
      frobImage (D.φT i) _ (X.obj.loc i) := by
  apply range_eq_frobImage _ _ (X.obj.loc i)
  intro v
  erw [ModuleCat.comp_apply, map_tensorUnit]
  exact localAction_integral D X i v

open scoped ChangeOfRings in
private lemma mem_range_comp_iff {R : Type u} [CommRing R] {P Q U : ModuleCat.{u} R}
    (f : P ⟶ Q) (g : Q ⟶ U) (hg : Function.Injective g.hom) (w : Q) (z : U) (hz : g w = z) :
    w ∈ Set.range f.hom ↔ z ∈ LinearMap.range (f ≫ g).hom := by
  subst z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, hg hv⟩

open scoped ChangeOfRings in
set_option maxRecDepth 2048 in
theorem intrinsic_test (D : FrobData d T) (hf : FrobFacts D) (X : FrobTuple D) (i : ι)
    (y : (extSc D.φB).obj (etRes (underlying X).obj)) :
    (((extSc D.φB).map (defectArrow (underlying X).obj i)) ≫
      pullComparison (algebraMap B (T i)) (D.algebraMap_comp i) (defect (underlying X).obj i)) y = 0 ↔
    inOverlap (underlying X).obj i (pullAction D X y) ∈
      frobImage (D.φT i) (algebraMap B (T i) d) (X.obj.loc i) := by
  let Y := (underlying X).obj
  let w : (extSc (D.φT i)).obj (ambient Y i) := pullToAmbient D Y i y
  have hq := ConcreteCategory.congr_hom (pullToAmbient_defect D Y i) y
  have ha := ConcreteCategory.congr_hom (pullToAmbient_action D X i) y
  simp only [ModuleCat.comp_apply, restrict_map_apply, overlapMap_apply] at ha
  have hi := localAction_isIso D hf X i
  have hinj := (ConcreteCategory.bijective_of_isIso (localAction D X i)).1
  rw [hq]
  change ((extSc (D.φT i)).map (toDefect Y i)).hom w = 0 ↔ _
  rw [intrinsic_exact D Y i w, ← localAction_range D X i]
  exact mem_range_comp_iff ((extSc (D.φT i)).map (toInvert _ (X.obj.loc i).M))
    (localAction D X i) hinj w (inOverlap Y i (pullAction D X y)) ha

open scoped ChangeOfRings in
theorem global_image (D : FrobData d T) (h : Core d T) (X : FrobTuple D)
    (z : (invert d).obj (frobObject D h X).M) :
    z ∈ frobImage D.φB d (frobObject D h X) ↔ etEval (underlying X).obj z ∈
      Set.range ((((extSc D.φB).map (inclusion (underlying X).obj)) ≫ pullAction D X).hom) := by
  have : Finite ι := h.finiteIndex
  have := etEval_isIso (underlying X).obj
  have hinj : Function.Injective (etEval (underlying X).obj).hom :=
    (ConcreteCategory.bijective_of_isIso (etEval (underlying X).obj)).1
  have key : Submodule.map ((res (toLoc d)).map (etEval (underlying X).obj)).hom
      (frobImage D.φB d (frobObject D h X)) =
      LinearMap.range ((((extSc D.φB).map (inclusion (underlying X).obj)) ≫ pullAction D X).hom) := by
    have heq : ∀ m : M (underlying X).obj,
        ((res (toLoc d)).map (etEval (underlying X).obj)).hom ((frobObject D h X).frob
          ((ModuleCat.extendRestrictScalarsAdj (frobToLoc D.φB d)).unit.app _ m)) =
        (((extSc D.φB).map (inclusion (underlying X).obj)) ≫ pullAction D X).hom
          (unitMap D.φB _ m) := fun m =>
      ((existsUnique_structure D h X).exists.choose_spec m).trans
        (pullAction_unit D X (inclusion (underlying X).obj m)).symm
    apply le_antisymm
    · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
      rintro _ ⟨m, rfl⟩
      exact ⟨unitMap D.φB _ m, (heq m).symm⟩
    · rw [LinearMap.range_eq_map, ← span_unit_eq_top D.φB (M (underlying X).obj),
        Submodule.map_span_le]
      rintro _ ⟨m, rfl⟩
      have hgen : (frobObject D h X).frob
          ((ModuleCat.extendRestrictScalarsAdj (frobToLoc D.φB d)).unit.app _ m) ∈
          frobImage D.φB d (frobObject D h X) := Submodule.subset_span ⟨m, rfl⟩
      exact ⟨_, hgen, heq m⟩
  constructor
  · intro hz
    have hmem := Submodule.mem_map_of_mem
      (f := ((res (toLoc d)).map (etEval (underlying X).obj)).hom) hz
    rw [key] at hmem
    exact hmem
  · rintro ⟨w, hw⟩
    have hmem : etEval (underlying X).obj z ∈ Submodule.map
        ((res (toLoc d)).map (etEval (underlying X).obj)).hom
        (frobImage D.φB d (frobObject D h X)) := by
      rw [key]
      exact ⟨w, hw⟩
    obtain ⟨z', hz', heq⟩ := hmem
    exact (hinj heq) ▸ hz'

open scoped ChangeOfRings in
theorem frobImage_iff (D : FrobData d T) (h : Core d T) (hf : FrobFacts D)
    (X : FrobTuple D) (z : (invert d).obj (frobObject D h X).M) :
    z ∈ frobImage D.φB d (frobObject D h X) ↔ ∀ i,
      inOverlap (underlying X).obj i (etEval (underlying X).obj z) ∈
        frobImage (D.φT i) (algebraMap B (T i) d) (X.obj.loc i) := by
  have hiso := pullAction_isIso D hf X
  have hbij := ConcreteCategory.bijective_of_isIso (pullAction D X)
  obtain ⟨y, hy⟩ := hbij.2 (etEval (underlying X).obj z)
  rw [global_image D h X z]
  have hrange : etEval (underlying X).obj z ∈
      Set.range ((((extSc D.φB).map (inclusion (underlying X).obj)) ≫ pullAction D X).hom) ↔
      y ∈ Set.range ((extSc D.φB).map (inclusion (underlying X).obj)).hom := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, hbij.1 (hw.trans hy.symm)⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, (congrArg (pullAction D X) hw).trans hy⟩
  rw [hrange, pulled_kernel D h hf _ y]
  refine forall_congr' fun i => ?_
  rw [intrinsic_test D hf X i y, hy]

open scoped ChangeOfRings in
theorem fractional_iff (X : WeakTuple d T) (z : X.et) (j : ℤ) :
    (∃ x : M X, z = ((dUnit d ^ j : (Localization.Away d)ˣ) : Localization.Away d) •
        (inclusion X x : X.et)) ↔
    ∀ i, ∃ v : X.loc i, inOverlap X i z =
      ((dUnit (algebraMap B (T i) d) ^ j : (TInvD d T i)ˣ) : TInvD d T i) •
        (toInvert (algebraMap B (T i) d) (X.loc i) v : (invert _).obj (X.loc i)) := by
  constructor
  · rintro ⟨x, rfl⟩ i
    obtain ⟨v, hv⟩ := x.2 i
    refine ⟨v, ?_⟩
    have h1 := inOverlap_smul X i
      ((dUnit d ^ j : (Localization.Away d)ˣ) : Localization.Away d) (inclusion X x)
    have h2 : inOverlap X i (inclusion X x) = toInvert (algebraMap B (T i) d) (X.loc i) v := hv
    rw [etMap_dUnit_zpow, h2] at h1
    exact h1
  · intro hz
    have hmem : (((dUnit d ^ j)⁻¹ : (Localization.Away d)ˣ) : Localization.Away d) • z ∈
        lattice X := by
      intro i
      obtain ⟨v, hv⟩ := hz i
      refine ⟨v, ?_⟩
      have h1 := inOverlap_smul X i
        (((dUnit d ^ j)⁻¹ : (Localization.Away d)ˣ) : Localization.Away d) z
      rw [hv, ← etMap_dUnit_zpow] at h1
      exact h1.trans (map_inv_smul_map_smul (etMap d T i) _ _)
    refine ⟨⟨_, hmem⟩, ?_⟩
    exact (unit_smul_inv_smul _ z).symm

open scoped ChangeOfRings in
theorem height (D : FrobData d T) (h : Core d T) (hf : FrobFacts D)
    (X : FrobTuple D) (a b : ℤ) (hab : a ≤ b) (hh : X.HasHeight a b) :
    HasHeight D.φB d (frobObject D h X) a b := by
  have : Finite ι := h.finiteIndex
  have := etEval_isIso (underlying X).obj
  have hinj : Function.Injective (etEval (underlying X).obj).hom :=
    (ConcreteCategory.bijective_of_isIso (etEval (underlying X).obj)).1
  have hev : ∀ (c : Localization.Away d) (m : M (underlying X).obj),
      etEval (underlying X).obj (c • (toInvert d (M (underlying X).obj) m :
        (invert d).obj (M (underlying X).obj))) = c • (inclusion (underlying X).obj m : _) := by
    intro c m
    exact ((etEval (underlying X).obj).hom.map_smul c _).trans
      (congrArg (fun w => c • w) (ConcreteCategory.congr_hom (etEval_unit (underlying X).obj) m))
  refine ⟨hab, strong_frobObject D h hf X, regular_intersection _, ?_, ?_⟩
  · intro m
    refine (frobImage_iff D h hf X _).2 fun i => ?_
    obtain ⟨v, hv⟩ := (fractional_iff (underlying X).obj _ b).1 ⟨m, hev _ m⟩ i
    exact mem_of_eq' hv ((hh.2 i).2.2.2.1 v)
  · intro x hx
    have hloc := (frobImage_iff D h hf X x).1 hx
    obtain ⟨m, hm⟩ := (fractional_iff (underlying X).obj
      (etEval (underlying X).obj x) a).2 fun i => (hh.2 i).2.2.2.2 _ (hloc i)
    exact ⟨m, hinj ((hm.trans (hev _ m).symm))⟩

/-! Concrete inputs: the facts of Section 2 proved in `PrimitivePurity/Proofs/Prism/`. -/

namespace Bridge
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (P : OrientedTransversalRegularPrism p A)
variable {n : ℕ}

theorem finite_ass : Finite P.Ass := (OrientedTransversalRegularPrism.ass_finite P).to_subtype

theorem noetherian_modP (n : ℕ) : IsNoetherianRing (P.ModP n) := by
  letI := P.regular
  infer_instance

theorem zero_modP : Subsingleton (P.ModP 0) := by
  apply Ideal.Quotient.subsingleton_iff.mpr
  simp only [pow_zero, Ideal.span_singleton_one]

open PrimitivePurity.Proof.Bridge in
/-- Divisibility in a principal quotient is membership in a two-generator ideal. -/
private lemma dvd_quot_mk_iff {R : Type*} [CommRing R] (a b x : R) :
    Ideal.Quotient.mk (Ideal.span {b}) a ∣ Ideal.Quotient.mk _ x ↔ x ∈ Ideal.span {a, b} := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
    obtain ⟨z, hz⟩ := hy
    exact Ideal.mem_span_pair.mpr ⟨y, z, by linear_combination -hz⟩
  · intro h
    obtain ⟨y, z, h⟩ := Ideal.mem_span_pair.mp h
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨z, by linear_combination -h⟩

open PrimitivePurity.Proof.Bridge in
/-- The kernel of a truncation of the adic completion is the extended power. -/
private lemma ker_evalₐ_eq_map' {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) (k : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I k).toRingHom =
      (I ^ k).map (algebraMap R (AdicCompletion I R)) := by
  ext x
  trans x ∈ (AdicCompletion.eval I R k).ker
  · have eq : I ^ k • (⊤ : Ideal R) = I ^ k := by simp [smul_eq_mul]
    change (Ideal.quotientEquivAlgOfEq R eq) (AdicCompletion.eval I R k x) = 0 ↔ _
    exact map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq R eq).injective
  · simp [← AdicCompletion.pow_smul_top_eq_ker_eval hI]

open PrimitivePurity.Proof.Bridge in
/-- A faithfully flat map stays faithfully flat modulo an ideal and its extension. -/
private lemma faithfullyFlat_quotientMap {R C : Type*} [CommRing R] [CommRing C] (f : R →+* C)
    (hf : f.FaithfullyFlat) (J : Ideal R) :
    (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).FaithfullyFlat := by
  let : Algebra R C := f.toAlgebra
  have : Module.FaithfullyFlat R C := hf
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr <| Module.FaithfullyFlat.of_linearEquiv _ _
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J).toLinearEquiv

open PrimitivePurity.Proof.Bridge in
private lemma faithfullyFlat_quotientMap_of_eq {R C : Type*} [CommRing R] [CommRing C]
    (f : R →+* C) (hf : f.FaithfullyFlat) (J : Ideal R) (I : Ideal C) (hI : J.map f = I)
    (h : J ≤ I.comap f) : (Ideal.quotientMap I f h).FaithfullyFlat := by
  subst hI
  exact faithfullyFlat_quotientMap f hf J

open PrimitivePurity.Proof.Bridge in
/-- A map between two quotients of `S` and of `Ŝ` that is compatible with `ι : S → Ŝ` is bijective
as soon as the kernels are `K` and `K Ŝ` and `S ⧸ K → Ŝ ⧸ K Ŝ` is bijective. -/
private lemma bijective_of_square {S S' Y Y' : Type*} [CommRing S] [CommRing S'] [CommRing Y]
    [CommRing Y'] (ι : S →+* S') (K : Ideal S) (σ : S →+* Y) (τ : S' →+* Y') (F : Y →+* Y')
    (hσ : Function.Surjective σ) (hτ : Function.Surjective τ)
    (hkσ : ∀ x, σ x = 0 ↔ x ∈ K) (hkτ : ∀ x, τ x = 0 ↔ x ∈ K.map ι)
    (hc : ∀ x, F (σ x) = τ (ι x))
    (hb : Function.Bijective (Ideal.quotientMap (K.map ι) ι Ideal.le_comap_map)) :
    Function.Bijective F := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := hσ y
    rw [hc, hkτ] at hy
    rw [hkσ]
    have h0 : Ideal.quotientMap (K.map ι) ι Ideal.le_comap_map (Ideal.Quotient.mk K x) =
        Ideal.quotientMap (K.map ι) ι Ideal.le_comap_map 0 := by
      rw [Ideal.quotientMap_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hy
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hb.1 h0)
  · intro y'
    obtain ⟨z, rfl⟩ := hτ y'
    obtain ⟨w, hw⟩ := hb.2 (Ideal.Quotient.mk _ z)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hw
    refine ⟨σ x, ?_⟩
    rw [hc, ← sub_eq_zero, ← map_sub, hkτ]
    exact hw

open PrimitivePurity.Proof.Bridge in
/-- An associated prime contains `pⁿ`, so it is recovered from its image in `A/pⁿ`. -/
private lemma comap_map_ass (hn : n ≠ 0) (i : P.Ass) :
    ((i : Ideal A).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n}))).comap
      (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n})) = (i : Ideal A) := by
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left,
    Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
  exact Ideal.pow_mem_of_mem _ (P.span_le_ass i (Ideal.subset_span (by simp)))
    _ (Nat.pos_of_ne_zero hn)

open PrimitivePurity.Proof.Bridge in
theorem exists_pointEquiv (hn : n ≠ 0) :
    ∃ e : P.Ass ≃ Point (P.dModP n), ∀ i, (e i : Ideal (P.ModP n)) =
      (i : Ideal A).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n})) := by
  let π := Ideal.Quotient.mk (Ideal.span {(p : A) ^ n})
  refine ⟨{ toFun := fun i => ⟨(i : Ideal A).map π, ?_⟩
            invFun := fun Q => ⟨(Q : Ideal (P.ModP n)).comap π, ?_⟩
            left_inv := fun i => Subtype.ext (comap_map_ass P hn i)
            right_inv := fun Q => Subtype.ext
              (Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective _) }, fun i => rfl⟩
  · exact (P.mem_minimalPrimes_dModP_iff hn _).mpr ((comap_map_ass P hn i).symm ▸ i.2)
  · exact (P.mem_minimalPrimes_dModP_iff hn _).mp Q.2

def pointEquiv (hn : n ≠ 0) := (exists_pointEquiv P hn).choose

open PrimitivePurity.Proof.Bridge in
private lemma pointEquiv_eq (hn : n ≠ 0) (i : P.Ass) :
    (pointEquiv P hn i : Ideal (P.ModP n)) =
      (i : Ideal A).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n})) :=
  (exists_pointEquiv P hn).choose_spec i

open PrimitivePurity.Proof.Bridge in
private lemma comap_pointEquiv (hn : n ≠ 0) (i : P.Ass) :
    (pointEquiv P hn i : Ideal (P.ModP n)).comap (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n})) =
      (i : Ideal A) := by
  rw [pointEquiv_eq, comap_map_ass P hn i]

open PrimitivePurity.Proof.Bridge in
private lemma mem_point_iff (hn : n ≠ 0) (i : P.Ass) (a : A) :
    Ideal.Quotient.mk (Ideal.span {(p : A) ^ n}) a ∈ (pointEquiv P hn i : Ideal (P.ModP n)) ↔
      a ∈ (i : Ideal A) := by
  change a ∈ (pointEquiv P hn i : Ideal (P.ModP n)).comap _ ↔ _
  rw [comap_pointEquiv P hn i]

open PrimitivePurity.Proof.Bridge in
theorem units_factor (hn : n ≠ 0) (i : P.Ass) (s : (pointEquiv P hn i : Ideal (P.ModP n)).primeCompl) :
    IsUnit (P.modPMap n i s) := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
  have ha : a ∈ (i : Ideal A).primeCompl := by
    rw [Ideal.mem_primeCompl_iff, ← mem_point_iff P hn i]
    exact Ideal.mem_primeCompl_iff.mp hs
  change IsUnit (P.modPMap n i (Ideal.Quotient.mk _ a))
  let S := Localization.AtPrime (i : Ideal A)
  rw [OrientedTransversalRegularPrism.modPMap, Ideal.quotientMap_mk,
    IsScalarTower.algebraMap_apply A S (P.ALoc i)]
  exact ((IsLocalization.map_units S ⟨a, ha⟩).map
    (algebraMap S (P.ALoc i))).map (Ideal.Quotient.mk _)

def charts (hn : n ≠ 0) : Charts (P.dModP n) (P.ALocModP n) where
  point := pointEquiv P hn
  toFactor i := IsLocalization.lift (units_factor P hn i)
  overBase i := IsLocalization.lift_comp (units_factor P hn i)

abbrev originalStalk (i : P.Ass) := Localization.AtPrime (i : Ideal A)
abbrev reducedStalk (i : P.Ass) (n : ℕ) := originalStalk P i ⧸ Ideal.span {(p : originalStalk P i) ^ n}

def reducedCompletionMap (i : P.Ass) (n : ℕ) : reducedStalk P i n →+* P.ALocModP n i :=
  Ideal.quotientMap _ (algebraMap (originalStalk P i) (P.ALoc i)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      map_natCast]
    exact Ideal.mem_span_singleton_self _)

open PrimitivePurity.Proof.Bridge in
private lemma algebraMapSubmonoid_eq (hn : n ≠ 0) (i : P.Ass) :
    Algebra.algebraMapSubmonoid (P.ModP n) (i : Ideal A).primeCompl =
      (pointEquiv P hn i : Ideal (P.ModP n)).primeCompl := by
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff, mem_point_iff]
  constructor
  · rintro ⟨z, hz, hzy⟩ hy
    rw [Ideal.Quotient.algebraMap_eq] at hzy
    rw [← mem_point_iff P hn i, ← hzy, mem_point_iff P hn i] at hy
    exact hz hy
  · intro hy
    exact ⟨y, hy, rfl⟩

open PrimitivePurity.Proof.Bridge in
private lemma isLocalization_reduced (hn : n ≠ 0) (i : P.Ass) :
    IsLocalization (pointEquiv P hn i : Ideal (P.ModP n)).primeCompl
      (originalStalk P i ⧸ (Ideal.span {(p : A) ^ n}).map (algebraMap A (originalStalk P i))) := by
  rw [← algebraMapSubmonoid_eq P hn i]
  infer_instance

open PrimitivePurity.Proof.Bridge in
private lemma map_span_pow (i : P.Ass) (n : ℕ) :
    (Ideal.span {(p : A) ^ n}).map (algebraMap A (originalStalk P i)) =
      Ideal.span {(p : originalStalk P i) ^ n} := by
  rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

open PrimitivePurity.Proof.Bridge in
private def stalkEquiv (hn : n ≠ 0) (i : P.Ass) :
    Localization.AtPrime (pointEquiv P hn i : Ideal (P.ModP n)) ≃+* reducedStalk P i n :=
  letI := isLocalization_reduced P hn i
  (IsLocalization.algEquiv (pointEquiv P hn i : Ideal (P.ModP n)).primeCompl _
    (originalStalk P i ⧸ (Ideal.span {(p : A) ^ n}).map
      (algebraMap A (originalStalk P i)))).toRingEquiv.trans
    (Ideal.quotEquivOfEq (map_span_pow P i n))

open PrimitivePurity.Proof.Bridge in
private lemma stalkEquiv_algebraMap (hn : n ≠ 0) (i : P.Ass) (a : A) :
    stalkEquiv P hn i (algebraMap (P.ModP n) _ (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk _ (algebraMap A (originalStalk P i) a) := by
  let := isLocalization_reduced P hn i
  rw [stalkEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
  exact Ideal.quotEquivOfEq_mk _ _

open PrimitivePurity.Proof.Bridge in
private lemma toFactor_algebraMap (hn : n ≠ 0) (i : P.Ass) (a : A) :
    (charts P hn).toFactor i (algebraMap (P.ModP n) _ (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk _ (algebraMap A (P.ALoc i) a) := by
  have h := RingHom.congr_fun ((charts P hn).overBase i) (Ideal.Quotient.mk _ a)
  rw [RingHom.comp_apply] at h
  rw [h]
  rfl

open PrimitivePurity.Proof.Bridge in
theorem stalk_identification (hn : n ≠ 0) (i : P.Ass) :
    ∃ e : Stalk ((charts P hn).point i) ≃+* reducedStalk P i n,
      (reducedCompletionMap P i n).comp e.toRingHom = (charts P hn).toFactor i ∧
      ∀ a : A, e (algebraMap (P.ModP n) _ (Ideal.Quotient.mk _ a)) =
        Ideal.Quotient.mk _ (algebraMap A (originalStalk P i) a) := by
  refine ⟨stalkEquiv P hn i, ?_, stalkEquiv_algebraMap P hn i⟩
  refine IsLocalization.ringHom_ext (M := (pointEquiv P hn i : Ideal (P.ModP n)).primeCompl)
    (S := Localization.AtPrime (pointEquiv P hn i : Ideal (P.ModP n))) ?_
  apply Ideal.Quotient.ringHom_ext
  ext a
  change reducedCompletionMap P i n
      (stalkEquiv P hn i (algebraMap (P.ModP n) _ (Ideal.Quotient.mk _ a))) =
    (charts P hn).toFactor i (algebraMap (P.ModP n) _ (Ideal.Quotient.mk _ a))
  rw [stalkEquiv_algebraMap, toFactor_algebraMap, reducedCompletionMap, Ideal.quotientMap_mk,
    ← IsScalarTower.algebraMap_apply]

open PrimitivePurity.Proof.Bridge in
theorem completion_faithful (i : P.Ass) :
    (algebraMap (originalStalk P i) (P.ALoc i)).FaithfullyFlat := by
  let := P.regular
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  refine ⟨fun m hm ↦ ?_⟩
  have hle : P.locIdeal i ≤ IsLocalRing.maximalIdeal (originalStalk P i) := by
    rw [OrientedTransversalRegularPrism.locIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, ← map_natCast (algebraMap A (originalStalk P i)),
        IsLocalization.AtPrime.to_map_mem_maximal_iff _ (i : Ideal A)]
      exact P.span_le_ass i (Ideal.subset_span (by simp))
    · rw [SetLike.mem_coe, IsLocalization.AtPrime.to_map_mem_maximal_iff _ (i : Ideal A)]
      exact P.span_le_ass i (Ideal.subset_span (by simp))
  have hfg : (P.locIdeal i).FG := Submodule.fg_span (Set.Finite.insert _ (Set.finite_singleton _))
  have hmax := AdicCompletion.isMaximal_map_of_le (P.locIdeal i)
    (IsLocalRing.maximalIdeal (originalStalk P i)) hle hfg
  rw [Ideal.smul_top_eq_map, IsLocalRing.eq_maximalIdeal hm]
  exact (Submodule.restrictScalars_eq_top_iff _ _ _).ne.mpr hmax.ne_top

open PrimitivePurity.Proof.Bridge in
private lemma reducedCompletionMap_faithful (i : P.Ass) (n : ℕ) :
    (reducedCompletionMap P i n).FaithfullyFlat := by
  unfold reducedCompletionMap
  exact faithfullyFlat_quotientMap_of_eq _ (completion_faithful P i) _ _
    (by rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]) _

open PrimitivePurity.Proof.Bridge in
theorem factor_faithful (hn : n ≠ 0) (i : P.Ass) : ((charts P hn).toFactor i).FaithfullyFlat := by
  obtain ⟨e, he, -⟩ := stalk_identification P hn i
  rw [← he]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (RingHom.FaithfullyFlat.of_bijective e.bijective) (reducedCompletionMap_faithful P i n)

open PrimitivePurity.Proof.Bridge in
theorem mixed_power_le (i : P.Ass) (n k : ℕ) :
    P.locIdeal i ^ (n + k) ≤ Ideal.span {(p : originalStalk P i)^n,
      (algebraMap A (originalStalk P i) P.d)^k} := by
  have h1 : P.locIdeal i = Ideal.span {(p : originalStalk P i)} ⊔
      Ideal.span {algebraMap A (originalStalk P i) P.d} := Ideal.span_insert _ _
  have h2 : Ideal.span {(p : originalStalk P i)^n, (algebraMap A (originalStalk P i) P.d)^k} =
      Ideal.span {(p : originalStalk P i)^n} ⊔
        Ideal.span {(algebraMap A (originalStalk P i) P.d)^k} := Ideal.span_insert _ _
  rw [h1, h2, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
  exact Ideal.sup_pow_add_le_pow_sup_pow

-- Modulo any open ideal the ORIGINAL ring and its completion have the same quotient.

open PrimitivePurity.Proof.Bridge in
theorem completion_mod_open {R : Type u} [CommRing R] [IsNoetherianRing R] (I J : Ideal R)
    (ho : ∃ m : ℕ, I ^ m ≤ J) :
    Function.Bijective (Ideal.quotientMap (J.map (algebraMap R (AdicCompletion I R)))
      (algebraMap R (AdicCompletion I R)) Ideal.le_comap_map) := by
  obtain ⟨m, hm⟩ := ho
  let ι := algebraMap R (AdicCompletion I R)
  let ev : AdicCompletion I R →+* R ⧸ I ^ m := (AdicCompletion.evalₐ I m).toRingHom
  have hev (a : R) : ev (ι a) = Ideal.Quotient.mk (I ^ m) a := AdicCompletion.evalₐ_of I m a
  have hker : RingHom.ker ev = (I ^ m).map ι := ker_evalₐ_eq_map' I (IsNoetherian.noetherian I) m
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hy
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hle : J.map ι ≤ (J.map (Ideal.Quotient.mk (I ^ m))).comap ev := by
      rw [Ideal.map_le_iff_le_comap]
      intro j hj
      rw [Ideal.mem_comap, Ideal.mem_comap, hev]
      exact Ideal.mem_map_of_mem _ hj
    have ha := hle hy
    rw [Ideal.mem_comap, hev, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hm] at ha
    exact ha
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ev x)
    refine ⟨Ideal.Quotient.mk J a, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    have hx : ι a - x ∈ RingHom.ker ev := by
      rw [RingHom.mem_ker, map_sub, hev, ha, sub_self]
    rw [hker] at hx
    exact Ideal.map_mono hm hx

open PrimitivePurity.Proof.Bridge in
theorem factor_trunc (hn : n ≠ 0) (i : P.Ass) (k : ℕ) :
    Function.Bijective (principalQuotMap ((charts P hn).toFactor i)
      ((algebraMap (P.ModP n) (Stalk ((charts P hn).point i)) (P.dModP n)) ^ k)) := by
  let := P.regular
  obtain ⟨e, he1, he2⟩ := stalk_identification P hn i
  let S := originalStalk P i
  let f := (charts P hn).toFactor i
  let r := (algebraMap (P.ModP n) (Stalk ((charts P hn).point i)) (P.dModP n)) ^ k
  have hf : ∀ y, f y = reducedCompletionMap P i n (e y) := fun y => by
    change (charts P hn).toFactor i y = _
    rw [← he1]
    rfl
  have her : e r = Ideal.Quotient.mk _ ((algebraMap A S P.d) ^ k) := by
    simp only [r, map_pow]
    rw [he2]
  have hfr : f r = Ideal.Quotient.mk _ ((algebraMap S (P.ALoc i) (algebraMap A S P.d)) ^ k) := by
    rw [hf, her, reducedCompletionMap, Ideal.quotientMap_mk, map_pow]
  let σ : S →+* (Stalk ((charts P hn).point i) ⧸ Ideal.span {r}) :=
    (Ideal.Quotient.mk _).comp (e.symm.toRingHom.comp (Ideal.Quotient.mk _))
  let τ : P.ALoc i →+* (P.ALocModP n i ⧸ Ideal.span {f r}) :=
    (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk _)
  refine bijective_of_square (algebraMap S (P.ALoc i))
    (Ideal.span {(p : S) ^ n, (algebraMap A S P.d) ^ k}) σ τ _ ?_ ?_ ?_ ?_ ?_
    (completion_mod_open (P.locIdeal i) _ ⟨n + k, mixed_power_le P i n k⟩)
  · exact Ideal.Quotient.mk_surjective.comp (e.symm.surjective.comp Ideal.Quotient.mk_surjective)
  · exact Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  · intro x
    change Ideal.Quotient.mk _ (e.symm (Ideal.Quotient.mk _ x)) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have : r ∣ e.symm (Ideal.Quotient.mk _ x) ↔ e r ∣ Ideal.Quotient.mk _ x := by
      constructor
      · intro h
        simpa using map_dvd e h
      · intro h
        simpa using map_dvd e.symm h
    rw [this, her, dvd_quot_mk_iff, Set.pair_comm ((algebraMap A S P.d) ^ k) ((p : S) ^ n)]
  · intro x
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hfr, dvd_quot_mk_iff,
      Ideal.map_span, Set.image_pair, map_pow, map_pow, map_natCast,
      Set.pair_comm ((algebraMap S (P.ALoc i) (algebraMap A S P.d)) ^ k) ((p : P.ALoc i) ^ n)]
  · intro x
    change Ideal.Quotient.mk _ (f (e.symm (Ideal.Quotient.mk _ x))) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (algebraMap S (P.ALoc i) x))
    rw [hf (e.symm _), RingEquiv.apply_symm_apply, reducedCompletionMap, Ideal.quotientMap_mk]

theorem core (n : ℕ) : Core (P.dModP n) (P.ALocModP n) where
  finiteIndex := finite_ass P
  noetherian := noetherian_modP P n
  regular := OrientedTransversalRegularPrism.isSMulRegular_dModP P n
  regularFactor := OrientedTransversalRegularPrism.isSMulRegular_d_ALocModP P n
  scalarIntersection := OrientedTransversalRegularPrism.exists_eq_of_forall_mem_range P n
  charts := by
    by_cases hn : n = 0
    · exact Or.inl (hn ▸ zero_modP P)
    · exact Or.inr ⟨charts P hn, factor_faithful P hn, factor_trunc P hn⟩

open PrimitivePurity.Proof.Bridge in
theorem cofinal_powers (n k : ℕ) (s : P.ModP n) :
    (P.φModP n s)^k ∣ s^(p * (k+n-1)) ∧ s^k ∣ (P.φModP n s)^(k+n-1) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨c, hc⟩ := P.frobenius_lift a
  have hφ : P.φModP n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ a ^ p + (p : P.ModP n) * Ideal.Quotient.mk _ c := by
    have h : P.φ a = a ^ p + p * c := by rw [← hc]; ring
    rw [OrientedTransversalRegularPrism.φModP, Ideal.quotientMap_mk, h, map_add, map_pow, map_mul,
      map_natCast]
  have hnil : ((p : P.ModP n) * Ideal.Quotient.mk _ c) ^ n = 0 := by
    rw [mul_pow, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : A) ^ n})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]
  rw [hφ]
  constructor
  · rw [pow_mul]
    exact Commute.add_pow_dvd_pow_of_pow_eq_zero_left (by omega) (Commute.all _ _) hnil
  · refine (pow_dvd_pow _ (Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos)).trans ?_
    rw [pow_mul]
    exact Commute.pow_dvd_add_pow_of_pow_eq_zero_right (by omega) (Commute.all _ _) hnil

open PrimitivePurity.Proof.Bridge in
theorem radicals (n : ℕ) (s : P.ModP n) :
    (Ideal.span {(P.φModP n) s}).radical = (Ideal.span {s}).radical := by
  obtain ⟨h1, h2⟩ := cofinal_powers P n 1 s
  rw [pow_one, Nat.add_sub_cancel_left] at h1 h2
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_span_singleton.mpr h2⟩
  · rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_radical_iff.mpr ⟨p * n, Ideal.mem_span_singleton.mpr h1⟩

theorem frobFacts (n : ℕ) : FrobFacts (P.frobData n) :=
  ⟨OrientedTransversalRegularPrism.φModP_flat P n, radicals P n⟩
end Bridge

theorem linearCore (h : Core d T) :
    (∀ M : ModuleCat.{u} B, IsReflexive d M →
        IsTuple d T ((baseChange d T).obj M)) ∧
    ∃ F : Tuple d T ⥤ CohRefl d,
      F.Full ∧ F.Faithful ∧
      ∃ η : F ⋙ (IsReflexive d).ι ⋙ baseChange d T ≅
          (IsTuple d T).ι,
        ∀ X : Tuple d T,
          Function.Injective (toInvert d (F.obj X).obj ≫
              (ModuleCat.restrictScalars (toLoc d)).map (η.hom.app X).et).hom ∧
          Set.range (toInvert d (F.obj X).obj ≫
              (ModuleCat.restrictScalars (toLoc d)).map (η.hom.app X).et).hom =
            intersectionSet d T X.obj :=
  ⟨tuple_baseChange h, linearFunctor h, linear_full h, linear_faithful h, linearEta h, linear_range h⟩

-- Verbatim type of the theorem statement. Only its proof is given here.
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
            intersectionSet (P.dModP n) (P.ALocModP n) X.obj :=
  linearCore (Bridge.core P n)

theorem frobeniusCore (D : FrobData d T) (h : Core d T) (hf : FrobFacts D) :
    (∀ M : WeakFrobMod D.φB d,
        IsReflexiveFrob d D.φB M →
          IsFrobTuple D ((baseChangeFrob D).obj M)) ∧
    ∃ F : FrobTuple D ⥤ CohReflFrob d D.φB,
      F.Full ∧ F.Faithful ∧
      ∃ η : F ⋙ (IsReflexiveFrob d D.φB).ι ⋙
          baseChangeFrob D ≅ (IsFrobTuple D).ι,
        (∀ X : FrobTuple D,
          Function.Injective (toInvert d (F.obj X).obj.M ≫
              (ModuleCat.restrictScalars (toLoc d)).map (η.hom.app X).et.hom).hom ∧
          Set.range (toInvert d (F.obj X).obj.M ≫
              (ModuleCat.restrictScalars (toLoc d)).map (η.hom.app X).et.hom).hom =
            intersectionSet d T X.obj.toWeakTuple) ∧
        ∀ (X : FrobTuple D) (a b : ℤ), a ≤ b → X.HasHeight a b →
          HasHeight D.φB d (F.obj X).obj a b :=
  ⟨frobTuple_baseChange D h, frobFunctor D h hf, frob_full D h hf, frob_faithful D h hf,
    frobEta D h hf, frob_range D h hf, height D h hf⟩

-- Verbatim type of the theorem statement. Only its proof is given here.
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
          HasHeight (P.frobData n).φB (P.dModP n) (F.obj X).obj a b :=
  frobeniusCore (P.frobData n) (Bridge.core P n) (Bridge.frobFacts P n)

end PrimitivePurity.Proof
