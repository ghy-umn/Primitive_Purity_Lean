import PrimitivePurity.Defs.FrobeniusModule
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Regular.IsSMulRegular

/-! Localization and scalar extension in the proof of Ogus.tex, lines 2026–2033. -/

open CategoryTheory
open scoped TensorProduct ChangeOfRings
noncomputable section
universe u
namespace PrimitivePurity.Proof.Difference

variable {R S : Type u} [CommRing R] [CommRing S]

abbrev unitTensor (g : R →+* S) {M : ModuleCat.{u} R} (x : M) :
    (ModuleCat.extendScalars g).obj M := (ModuleCat.extendRestrictScalarsAdj g).unit.app M x

private lemma tensorEquiv [a : Algebra R S] (M : ModuleCat.{u} R) :
    ∃ e : (ModuleCat.extendScalars (algebraMap R S)).obj M ≃ₗ[S] S ⊗[R] M,
      ∀ x : M, e (unitTensor (algebraMap R S) x) = 1 ⊗ₜ[R] x := by
  let f := algebraMap R S
  suffices aux : ∀ (b : Algebra R S) (_ : b = f.toAlgebra),
      letI := b
      ∃ e : (ModuleCat.extendScalars f).obj M ≃ₗ[S] S ⊗[R] M,
        ∀ x : M, e (unitTensor f x) = 1 ⊗ₜ[R] x from
    aux a toAlgebra_algebraMap.symm
  intro b hb
  subst b
  exact ⟨LinearEquiv.refl _ _, fun _ ↦ rfl⟩

theorem injective_toInvert {d : R} (M : ModuleCat.{u} R) (hd : IsSMulRegular M d) :
    Function.Injective (toInvert d M) := by
  obtain ⟨e, he⟩ := tensorEquiv (S := Localization.Away d) M
  intro x y h
  have hh := congrArg e h
  change e (unitTensor _ x) = e (unitTensor _ y) at hh
  rw [he, he] at hh
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers d)
    (TensorProduct.mk R (Localization.Away d) M 1)).mp hh
  exact hd.pow k hk

private theorem clear (d : R) (M : ModuleCat.{u} R) (z : (invert d).obj M) :
    ∃ k : ℕ, ∃ x : M, toLoc d (d ^ k) • z = toInvert d M x := by
  obtain ⟨e, he⟩ := tensorEquiv (S := Localization.Away d) M
  obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, hk⟩ := IsLocalizedModule.surj (Submonoid.powers d)
    (TensorProduct.mk R (Localization.Away d) M 1) (e z)
  refine ⟨k, x, e.injective ?_⟩
  rw [map_smul, show toInvert d M x = unitTensor (toLoc d) x from rfl, he, algebraMap_smul]
  exact hk

theorem raiseExponent {d : R} {M : Type*} [AddCommGroup M] [Module R M] {U : Submodule R M}
    {x : M} {k l : ℕ} (h : k ≤ l) (hx : d ^ k • x ∈ U) : d ^ l • x ∈ U := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, mul_smul]
  exact U.smul_mem _ hx

theorem existsExponent {d : R} {M N : ModuleCat.{u} R} [Module.Finite R N]
    (f : M ⟶ N) (hd : IsSMulRegular N d) [IsIso ((invert d).map f)] :
    ∃ k : ℕ, ∀ y : N, d ^ k • y ∈ LinearMap.range f.hom := by
  classical
  have point (y : N) : ∃ k : ℕ, d ^ k • y ∈ LinearMap.range f.hom := by
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso ((invert d).map f)).2 (toInvert d N y)
    obtain ⟨k, x, hx⟩ := clear d M z
    refine ⟨k, x, injective_toInvert N hd ?_⟩
    change (invert d).map f (toInvert d M x) = toInvert d N (d ^ k • y)
    rw [← hx, map_smul, hz, map_smul]
    rfl
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top (R := R) (M := N))
  let k := t.sup (fun y ↦ (point y).choose)
  refine ⟨k, fun y ↦ ?_⟩
  have hy : y ∈ Submodule.span R (↑t : Set N) := ht.symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz =>
    exact raiseExponent (Finset.le_sup (f := fun y ↦ (point y).choose) hz)
      (point z).choose_spec
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

theorem regular_extend (g : R →+* S) (hg : g.Flat) {d : R} (M : ModuleCat.{u} R)
    (hd : IsSMulRegular M d) : IsSMulRegular ((ModuleCat.extendScalars g).obj M) (g d) := by
  let := g.toAlgebra
  let : Module.Flat R S := hg
  have h := hd.lTensor S
  intro x y hxy
  apply h
  exact (algebraMap_smul S d (show S ⊗[R] M from x)).symm.trans
    (hxy.trans (algebraMap_smul S d (show S ⊗[R] M from y)))

theorem mem_range_of_unitTensor (g : R →+* S) (hg : g.FaithfullyFlat) {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (y : N)
    (hy : unitTensor g y ∈ LinearMap.range ((ModuleCat.extendScalars g).map f).hom) :
    y ∈ LinearMap.range f.hom := by
  let U := LinearMap.range f.hom
  let Q := ModuleCat.of R (N ⧸ U)
  let q : N ⟶ Q := ModuleCat.ofHom U.mkQ
  have hcomp : f ≫ q = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero U).mpr ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hy
  have hzero : unitTensor g (q y) = 0 := calc
    _ = (ModuleCat.extendScalars g).map q (unitTensor g y) := rfl
    _ = (ModuleCat.extendScalars g).map (f ≫ q) z := by rw [← hz, Functor.map_comp]; rfl
    _ = 0 := by rw [hcomp, Functor.map_zero]; rfl
  let := g.toAlgebra
  let : Module.FaithfullyFlat R S := hg
  apply (Submodule.Quotient.mk_eq_zero U).mp
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff R Q (A := S) (q y)).mp hzero

end PrimitivePurity.Proof.Difference
