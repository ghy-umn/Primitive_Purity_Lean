import PrimitivePurity.Defs.FrobeniusModule
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Reflexive modules over `A/pⁿA` (Definition 3.3(2))

Source: arXiv:2606.22637v1, Definition 3.3(2) (`def:ref_Frob_mod`), `Ogus.tex` lines 1428–1441:

> A finitely generated module `M` over `A/pⁿA` is called *reflexive* if `M` is `I`-torsionfree,
> the localization `M[1/I]` is finite projective over `A/pⁿA[1/I]`, and the reduction `M/IM` is
> generically locally free over `A/(pⁿ, I)A`.

Stated for any commutative ring `B` (playing `A/pⁿA`) and `d ∈ B` (a generator of `I`).
"Generically locally free over `B/dB`" is read as (deviation V7): for every prime
`Q` of `B` minimal over `d` (equivalently, every generic point of `Spec(B/dB)`), the stalk
`(M/dM)_Q = M_Q/dM_Q` is free over `(B/dB)_Q = B_Q/dB_Q`. This is a generic-stalk test. On the
noetherian rings of Theorem 3.23 it is equivalent to `M/dM` being locally free on a dense open of
`Spec(B/dB)`; on arbitrary rings it can be weaker.

`Coh_refl(A/pⁿA)` is the full subcategory of reflexive modules, and `Coh^φ_refl(A/pⁿA)` the full
subcategory of weak Frobenius modules whose underlying module is reflexive and which are
Frobenius modules (Def. 3.3, last paragraph, with Def. 3.1).
-/

open CategoryTheory

namespace PrimitivePurity

universe u

variable {B : Type u} [CommRing B] (d : B)

instance isPrime_of_mem_minimalPrimes (Q : (Ideal.span {d}).minimalPrimes) :
    (Q : Ideal B).IsPrime :=
  Q.2.1.1

/-- Definition 3.3(2), with `I = (d)`: `M` is finitely generated, `d`-torsionfree, `M[1/d]` is
finite projective over `B[1/d]`, and for every prime `Q` minimal over `d`, `M_Q/dM_Q` is free
over `B_Q/dB_Q` (generic-stalk reading, V7). -/
def IsReflexive : ObjectProperty (ModuleCat.{u} B) := fun M =>
  Module.Finite B M ∧ IsSMulRegular M d ∧
    Module.Finite (Localization.Away d) (LocalizedModule (Submonoid.powers d) M) ∧
    Module.Projective (Localization.Away d) (LocalizedModule (Submonoid.powers d) M) ∧
    ∀ Q : (Ideal.span {d}).minimalPrimes,
      Module.Free
        (Localization.AtPrime (Q : Ideal B) ⧸
          Ideal.span {algebraMap B (Localization.AtPrime (Q : Ideal B)) d})
        (LocalizedModule (Q : Ideal B).primeCompl M ⧸
          (Ideal.span {algebraMap B (Localization.AtPrime (Q : Ideal B)) d}) •
            (⊤ : Submodule (Localization.AtPrime (Q : Ideal B))
              (LocalizedModule (Q : Ideal B).primeCompl M)))

/-- `Coh_refl(B)`. -/
abbrev CohRefl := (IsReflexive d).FullSubcategory

variable (φ : B →+* B)

/-- `Coh^φ_refl(B)`: Frobenius modules (Def. 3.1(2)) whose underlying module is reflexive. -/
def IsReflexiveFrob : ObjectProperty (WeakFrobMod φ d) := fun X =>
  IsReflexive d X.M ∧ IsFrobenius φ d X

/-- `Coh^φ_refl(B)`. -/
abbrev CohReflFrob := (IsReflexiveFrob d φ).FullSubcategory

end PrimitivePurity
