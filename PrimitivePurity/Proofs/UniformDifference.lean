import PrimitivePurity.Proofs.UniformDifference.Module
import PrimitivePurity.Proofs.UniformDifference.Ring

/-! The uniform difference lemma, Ogus.tex, lines 2016–2036. -/

open CategoryTheory
open scoped ChangeOfRings
noncomputable section
universe u
namespace PrimitivePurity.Proof
namespace Difference

variable {R : Type u} [CommRing R] {φ : R →+* R} {d : R}

private abbrev pull (X : WeakFrobMod φ d) := (ModuleCat.extendScalars φ).obj X.M

/-- The integral Frobenius pullback maps to the localized lattice. -/
private def action (X : WeakFrobMod φ d) :
    pull X ⟶ (ModuleCat.restrictScalars (toLoc d)).obj ((invert d).obj X.M) :=
  toInvert d (pull X) ≫ (ModuleCat.restrictScalars (toLoc d)).map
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

private lemma action_comm {X Y : WeakFrobMod φ d} (f : X ⟶ Y) (v : pull X) :
    action Y ((ModuleCat.extendScalars φ).map f.hom v) = (invert d).map f.hom (action X v) := by
  have h : (ModuleCat.extendScalars φ).map f.hom ≫ action Y =
      action X ≫ (ModuleCat.restrictScalars (toLoc d)).map ((invert d).map f.hom) := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change action Y (unitTensor φ (f.hom x)) = (invert d).map f.hom (action X (unitTensor φ x))
    rw [action_unit, action_unit]
    exact ConcreteCategory.congr_hom f.comm (unitTensor (frobToLoc φ d) x)
  exact ConcreteCategory.congr_hom h v

private abbrev coeff (d : R) (i : ℤ) : Localization.Away d :=
  ((dUnit d ^ i : (Localization.Away d)ˣ) : Localization.Away d)

private lemma coeff_nat (d : R) (k : ℕ) : coeff d k = toLoc d (d ^ k) := by
  rw [map_pow]
  simp only [coeff, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

private lemma coeff_add (d : R) (i j : ℤ) : coeff d (i + j) = coeff d i * coeff d j := by
  simp only [coeff, zpow_add, Units.val_mul]

/-- The two height bounds transport an annihilator to the Frobenius pullback. -/
private lemma pull_bound {a b : ℤ} {X Y : WeakFrobMod φ d} (f : X ⟶ Y)
    (hX : HasHeight φ d X a b) (hY : HasHeight φ d Y a b)
    (hd : IsSMulRegular (pull Y) d) {k : ℕ}
    (hk : ∀ y : Y.M, d ^ k • y ∈ LinearMap.range f.hom.hom) (v : pull Y) :
    d ^ (k + (b - a).toNat) • v ∈ LinearMap.range ((ModuleCat.extendScalars φ).map f.hom).hom := by
  have hi : IsIso Y.frob := hY.2.1.2
  have ha : action Y v ∈ frobImage φ d Y := action_range Y ▸ ⟨v, rfl⟩
  obtain ⟨y, hy⟩ := hY.2.2.2.2 _ ha
  obtain ⟨x, hx⟩ := hk y
  have hb := hX.2.2.2.1 x
  rw [← action_range] at hb
  obtain ⟨u, hu⟩ := hb
  refine ⟨u, ?_⟩
  have hinj : Function.Injective (action Y) :=
    (ConcreteCategory.bijective_of_isIso Y.frob).1.comp
      ((ConcreteCategory.bijective_of_isIso ((ModuleCat.extendScalarsComp φ (toLoc d)).inv.app Y.M)).1.comp
        (injective_toInvert _ hd))
  apply hinj
  rw [action_comm, map_smul]
  change (invert d).map f.hom (action X u) =
    toLoc d (d ^ (k + (b - a).toNat)) • (action Y v : (invert d).obj Y.M)
  rw [hu, hy]
  erw [((invert d).map f.hom).hom.map_smul (coeff d b)]
  change coeff d b • toInvert d Y.M (f.hom x) =
    toLoc d (d ^ (k + (b - a).toNat)) • (coeff d a • (toInvert d Y.M y : (invert d).obj Y.M))
  change f.hom x = d ^ k • y at hx
  rw [hx, map_smul]
  change coeff d b • (toLoc d (d ^ k) • (toInvert d Y.M y : (invert d).obj Y.M)) = _
  rw [smul_smul, smul_smul, ← coeff_nat, ← coeff_nat, ← coeff_add, ← coeff_add]
  have hab := hX.1
  congr 2
  omega

end Difference

open Difference

/-- A module-independent power of the prism generator kills the cokernel of any inclusion
of two lattices of the prescribed height which becomes an isomorphism after inversion. -/
theorem coker_torsion_of_height {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
    (P : OrientedTransversalRegularPrism p A) (n : ℕ) (a b : ℤ) (hab : a ≤ b) :
    ∃ r : ℕ, ∀ (M₁ M₂ : WeakFrobMod (P.frobData n).φB (P.dModP n)) (f : M₁ ⟶ M₂),
      HasHeight (P.frobData n).φB (P.dModP n) M₁ a b → HasHeight (P.frobData n).φB (P.dModP n) M₂ a b →
      Function.Injective f.hom.hom → IsIso ((invert (P.dModP n)).map f.hom) →
      ∀ y : M₂.M, P.dModP n ^ r • y ∈ LinearMap.range f.hom.hom := by
  classical
  let s := p ^ n
  let w := (b - a).toNat
  let d := P.dModP n
  let φ := P.φModP n
  have hp := (Fact.out : p.Prime).two_le
  have hs : 0 < s := pow_pos (by omega : 0 < p) n
  have he : φ d ^ s = d ^ (p * s) := (P.φModP_pow_eq n d).trans (pow_mul d p s).symm
  refine ⟨s * (w + 2), ?_⟩
  intro X Y f ⟨_, hX⟩ hY _ hiso
  let : Module.Finite (P.ModP n) Y.M := hY.2.1.1
  have hdφ := (regular_extend φ (P.φModP_flat n) Y.M hY.2.2.1).pow s
  rw [he] at hdφ
  have hpos : 0 < p * s := Nat.mul_pos (by omega) hs
  have hd := (IsSMulRegular.pow_iff hpos).mp hdφ
  let kills (j : ℕ) := ∀ y : Y.M, d ^ (s * j) • y ∈ LinearMap.range f.hom.hom
  obtain ⟨k, hk⟩ := existsExponent f.hom hY.2.2.1
  have hex : ∃ j, kills j := ⟨k, fun y ↦ raiseExponent (Nat.le_mul_of_pos_left k hs) (hk y)⟩
  let j := Nat.find hex
  have hj : kills j := Nat.find_spec hex
  have hbound : j ≤ w + 2 := by
    by_contra! hlarge
    have hjpos : j - 1 < j := by omega
    apply Nat.find_min hex hjpos
    intro y
    apply mem_range_of_unitTensor φ (P.φModP_faithfullyFlat n) f.hom
    have hunit : unitTensor φ (d ^ (s * (j - 1)) • y) =
        d ^ ((p * s) * (j - 1)) • unitTensor φ y := by
      change (ModuleCat.extendRestrictScalarsAdj φ).unit.app Y.M _ = _
      rw [map_smul]
      change φ (d ^ (s * (j - 1))) • unitTensor φ y = _
      rw [map_pow, pow_mul (φ d), he, ← pow_mul]
    rw [hunit]
    apply raiseExponent _ (pull_bound f ⟨hab, hX⟩ hY hd hj (unitTensor φ y))
    change s * j + w ≤ (p * s) * (j - 1)
    have h1 := Nat.mul_le_mul_right (s * (j - 1)) hp
    have h2 := Nat.le_mul_of_pos_left (j - 2) hs
    have hj' : j = (j - 2) + 2 := by omega
    have hj'' : j - 1 = (j - 2) + 1 := by omega
    rw [Nat.mul_assoc]
    refine le_trans ?_ h1
    nth_rw 1 [hj']
    rw [hj'', Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  exact fun y ↦ raiseExponent (Nat.mul_le_mul_left s hbound) (hj y)

end PrimitivePurity.Proof
