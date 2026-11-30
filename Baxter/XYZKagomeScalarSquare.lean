/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeScalarInsertion
import Baxter.XYZKagomeRawSquareOperators
import Baxter.XYZKagomeCubicalInduction

/-! The two chart expressions of a scalar give a closed fourfold
square when the complementary cycle has a primitive on the torus. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

def rawScalarHom (p : Fin k → TorusAlgebra n) : RawArray n k →ₗ[ℂ] RawArray n k :=
  (scalarHomotopy p).restrictScalars ℂ

theorem rawScalarHom_anticommutes (p : Fin k → TorusAlgebra n) (v : RawArray n k) :
    rawSign (rawScalarHom p v) = -rawScalarHom p (rawSign v) := by
  funext S
  change (-1:ℂ)^S.card • ((scalarHomotopy p v) S)= -((scalarHomotopy p (rawSign v)) S)
  simp only [scalarHomotopy,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    Finset.smul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · let T := S.erase i
    have hc : T.card+1=S.card := Finset.card_erase_add_one hi
    change (-1:ℂ)^S.card • (p i*insertGenerator i v S)= -(p i*insertGenerator i (rawSign v) S)
    simp only [insertGenerator,if_pos hi]
    change (-1:ℂ)^S.card • (p i*(exteriorSign T i*v T))= -(p i*(exteriorSign T i*((-1:ℂ)^T.card • v T)))
    rw [←hc,pow_succ,mul_neg_one,neg_smul]
    simp only [Algebra.smul_def]; ring
  · simp [insertLinear,insertGenerator,hi]

abbrev rawTotal := cubicalTotal (rawLinear e index z) (rawSign (n:=n) (k:=k))

theorem rawScalarHom_total (p : Fin k → TorusAlgebra n) (v : SpinCell → RawArray n k) (c : SpinCell) :
    rawTotal e index z (fun t => rawScalarHom p (v t)) c+
      rawScalarHom p (rawTotal e index z v c)=(∑ i,p i*rawRows e index z i) • v c := by
  let H := rawScalarHom p
  let D := rawLinear e index z
  have ce : cellBoundary (fun t => H (v t)) c=H (cellBoundary v c) := cellBoundary_hom H.toAddMonoidHom _ _
  change (D (H (v c))+rawSign (cellBoundary (fun t => H (v t)) c))+H (D (v c)+rawSign (cellBoundary v c))=_
  rw [ce,rawScalarHom_anticommutes,map_add]
  calc
    _=D (H (v c))+H (D (v c)) := by abel
    _=_ := scalarHomotopy_identity (rawRows e index z) p (v c)

theorem rawTotal_sub (v w : SpinCell → RawArray n k) (c : SpinCell) :
    rawTotal e index z (v-w) c=rawTotal e index z v c-rawTotal e index z w c := cubicalTotal_sub _ _ _ _ _

private theorem fourfold_total (v : SpinCell → RawSquare n k) (c : SpinCell) :
    cubicalTotal (squareLinear e index z) squareSign v c=(
      rawTotal e index z (fun t => (v t).1) c,
      (v c).1-rawTotal e index z (fun t => (v t).2.1) c,
      (v c).1-rawTotal e index z (fun t => (v t).2.2.1) c,
      (v c).2.2.1-(v c).2.1+rawTotal e index z (fun t => (v t).2.2.2) c) := by
  let A := RawArray n k
  have first (f : SpinCell → RawSquare n k) : cellBoundary (fun s => (f s).1) c=(cellBoundary f c).1 :=
    cellBoundary_hom (AddMonoidHom.fst A _) f c
  have b := cellBoundary_hom ((AddMonoidHom.fst A _).comp (AddMonoidHom.snd A _)) v c
  have d := cellBoundary_hom ((AddMonoidHom.fst A _).comp ((AddMonoidHom.snd A _).comp (AddMonoidHom.snd A _))) v c
  have l := cellBoundary_hom ((AddMonoidHom.snd A A).comp ((AddMonoidHom.snd A _).comp (AddMonoidHom.snd A _))) v c
  change cellBoundary (fun t => (v t).2.1) c=(cellBoundary v c).2.1 at b
  change cellBoundary (fun t => (v t).2.2.1) c=(cellBoundary v c).2.2.1 at d
  change cellBoundary (fun t => (v t).2.2.2) c=(cellBoundary v c).2.2.2 at l
  simp only [rawTotal,cubicalTotal,first,b,d,l,rawLinear_apply]
  let w := cellBoundary v c
  change (rawD e index z (v c).1+rawParity w.1,_,_,_)=(_,_,_,_)
  apply Prod.ext
  · rfl
  apply Prod.ext
  · change (v c).1-rawD e index z (v c).2.1+(-rawParity w.2.1)=(v c).1-(rawD e index z (v c).2.1+rawParity w.2.1)
    abel
  · apply Prod.ext
    · change (v c).1-rawD e index z (v c).2.2.1+(-rawParity w.2.2.1)=(v c).1-(rawD e index z (v c).2.2.1+rawParity w.2.2.1)
      abel
    · change (v c).2.2.1-(v c).2.1+rawD e index z (v c).2.2.2+rawParity w.2.2.2=_
      exact add_assoc _ _ _

/-- If the two chart homotopies multiply by the same scalar, their
difference sends a global torus primitive to the overlap primitive with
the sign prescribed by the raw square differential. -/
theorem scalar_square_closed (p q : Fin k → TorusAlgebra n) (h : TorusAlgebra n)
    (hp : ∑ i,p i*rawRows e index z i=h) (hq : ∑ i,q i*rawRows e index z i=h)
    (v a : SpinCell → RawArray n k) (c : SpinCell)
    (hv : rawTotal e index z v c=0) (ha : rawTotal e index z a c=v c) :
    let b := fun t => (h • v t,rawScalarHom p (v t),rawScalarHom q (v t),rawScalarHom q (a t)-rawScalarHom p (a t))
    cubicalTotal (squareLinear e index z) squareSign b c=0 := by
  dsimp only
  rw [fourfold_total]
  have left := rawScalarHom_total e index z p v c
  have right := rawScalarHom_total e index z q v c
  rw [hv,map_zero,add_zero,hp] at left
  rw [hv,map_zero,add_zero,hq] at right
  have pa := rawScalarHom_total e index z p a c
  have qa := rawScalarHom_total e index z q a c
  rw [ha,hp] at pa
  rw [ha,hq] at qa
  have ce : cellBoundary (fun t => h • v t) c=h • cellBoundary v c :=
    cellBoundary_hom ((h • (LinearMap.id : RawArray n k →ₗ[TorusAlgebra n] _)).toAddMonoidHom) v c
  have zero : rawTotal e index z (fun t => h • v t) c=0 := by
    change arrayLinear (rawRows e index z) (h • v c)+rawSign (cellBoundary (fun t => h • v t) c)=0
    rw [ce,map_smul]
    have comm : rawSign (h • cellBoundary v c)=h • rawSign (cellBoundary v c) := by
      funext S; change (-1:ℂ)^S.card • (h*(cellBoundary v c S))=h*((-1:ℂ)^S.card • cellBoundary v c S)
      rw [Algebra.smul_def,Algebra.smul_def]; ring
    rw [comm,←smul_add]
    exact (congrArg (h • ·) hv).trans (smul_zero _)
  apply Prod.ext zero
  apply Prod.ext (sub_eq_zero.mpr left.symm)
  apply Prod.ext (sub_eq_zero.mpr right.symm)
  change rawScalarHom q (v c)-rawScalarHom p (v c)+rawTotal e index z
    ((fun t => rawScalarHom q (a t))-(fun t => rawScalarHom p (a t))) c=0
  rw [rawTotal_sub,eq_sub_of_add_eq qa,eq_sub_of_add_eq pa]
  abel

end Baxter.XYZ.Cech
