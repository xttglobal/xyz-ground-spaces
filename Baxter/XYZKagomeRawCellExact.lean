/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCellSquareExact
import Baxter.XYZKagomeRawCellTransport

/-! Excision of the refinement square expressed in the same raw spin
coordinates as the augmented cubical differential. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y)
variable (index : Fin k ≃ (Cell x y × Bool) × Bool)

private theorem restore_add (c t : Fin n → Option Bool) (a b : ExteriorArray k (cellRing t)) :
    restoreArray e index c t (a+b)=restoreArray e index c t a+restoreArray e index c t b := by
  funext s
  simp [restoreArray,restoreCell,mul_add]

private theorem restore_sub (c t : Fin n → Option Bool) (a b : ExteriorArray k (cellRing t)) :
    restoreArray e index c t (a-b)=restoreArray e index c t a-restoreArray e index c t b := by
  funext s
  simp [restoreArray,restoreCell,mul_sub]

private theorem restore_zero (c t : Fin n → Option Bool) :
    restoreArray e index c t (0 : ExteriorArray k (cellRing t))=0 := by
  funext s
  simp [restoreArray,restoreCell]

private theorem char_id (c : Fin n → Option Bool) (a : cellRing c) :
    characterInclusion (le_refl (cellSemigroup c)) a=a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r => simp [characterInclusion]; rfl

private theorem all_refines (c : Fin n → Option Bool) : Refines c (overlapCell n) :=
  fun i b h => by simp [overlapCell] at h

variable [NeZero x] [NeZero y]

/-- Exactness in raw Laurent coordinates, including the support
condition on the ambient and both principal cubical cells. -/
theorem raw_cell_exact (z : ℂ) (hz : z^2≠1) (c : Fin n → Option Bool) (v : RawSquare n k)
    (regular : squareAllowed e index c v) (closed : squareD e index z v=0) :
    ∃ w : RawSquare n k,squareAllowed e index c w ∧ squareD e index z w=v := by
  let f := cellRows e c index z
  let U := principalCell false c
  let V := principalCell true c
  let W := overlapCell n
  let i := principalInclusion c false
  let j := principalInclusion c true
  let p := overlapInclusion U
  let q := overlapInclusion V
  let C (t : Fin n → Option Bool) := restoreArray e index c t
  let D := rawD e index z
  have refl : Refines c c := fun _ _ h => h
  have HC (a) : C c (arrayD f a)=D (C c a) := by
    have h := restore_arrayD e index z refl a
    have eq : characterInclusion (refines_inclusion refl) ∘ f=f := funext (fun j => char_id c (f j))
    rwa [eq] at h
  have HU (a) : C U (arrayD (i ∘ f) a)=D (C U a) := restore_arrayD e index z (principal_refines false c) a
  have HV (a) : C V (arrayD (j ∘ f) a)=D (C V a) := restore_arrayD e index z (principal_refines true c) a
  have HW (a) : C W (arrayD (p ∘ i ∘ f) a)=D (C W a) := by
    have eq : p ∘ i ∘ f=characterInclusion (refines_inclusion (all_refines c)) ∘ f :=
      funext (fun t => characterInclusion_comp _ _ (f t))
    rw [eq]; exact restore_arrayD e index z (all_refines c) a
  have ri (a) : C U (i ∘ a)=C c a := funext (fun s => restore_restriction _ c (principal_refines false c) _)
  have rj (a) : C V (j ∘ a)=C c a := funext (fun s => restore_restriction _ c (principal_refines true c) _)
  have rp (a) : C W (p ∘ a)=C U a := funext (fun s => restore_restriction _ c (all_refines U) _)
  have rq (a) : C W (q ∘ a)=C V a := funext (fun s => restore_restriction _ c (all_refines V) _)
  obtain ⟨a,ha⟩ := (restoreArray_iff e index refl _).mp regular.1
  obtain ⟨b,hb⟩ := (restoreArray_iff e index (principal_refines false c) _).mp regular.2.1
  obtain ⟨d,hd⟩ := (restoreArray_iff e index (principal_refines true c) _).mp regular.2.2.1
  obtain ⟨l,hl⟩ := (restoreArray_iff e index (all_refines c) _).mp regular.2.2.2
  change C c a=v.1 at ha
  change C U b=v.2.1 at hb
  change C V d=v.2.2.1 at hd
  change C W l=v.2.2.2 at hl
  have hx : arrayD f a=0 := (restoreArray_injective e index c c) (by
    change C c (arrayD f a)=C c 0
    rw [HC,ha,show C c 0=0 from restore_zero e index c c]
    exact congrArg Prod.fst closed)
  have hy : arrayD (i ∘ f) b=i ∘ a := (restoreArray_injective e index c U) (by
    change C U _=C U _
    rw [HU,ri,ha,hb]; exact (sub_eq_zero.mp (congrArg (fun b : RawSquare n k => b.2.1) closed)).symm)
  have hz' : arrayD (j ∘ f) d=j ∘ a := (restoreArray_injective e index c V) (by
    change C V _=C V _
    rw [HV,rj,ha,hd]; exact (sub_eq_zero.mp (congrArg (fun b : RawSquare n k => b.2.2.1) closed)).symm)
  have hw : arrayD (p ∘ i ∘ f) l=p ∘ b-q ∘ d := (restoreArray_injective e index c W) (by
    change C W _=C W _
    rw [HW,show C W (p ∘ b-q ∘ d)=C W (p ∘ b)-C W (q ∘ d) from restore_sub _ _ _ _ _ _,rp,rq,hl,hb,hd]
    have H : v.2.2.1-v.2.1+D v.2.2.2=0 := congrArg (fun b : RawSquare n k => b.2.2.2) closed
    exact (eq_neg_of_add_eq_zero_right H).trans (neg_sub _ _))
  obtain ⟨A,B,E,F,hA,hB,hE,hF⟩ := cell_square_exact e index c z hz a b d l hx hy hz' hw
  refine ⟨(C c A,C U B,C V E,C W F),⟨(restoreArray_iff _ _ refl _).mpr ⟨_,rfl⟩,
    (restoreArray_iff _ _ (principal_refines false c) _).mpr ⟨_,rfl⟩,
    (restoreArray_iff _ _ (principal_refines true c) _).mpr ⟨_,rfl⟩,
    (restoreArray_iff _ _ (all_refines c) _).mpr ⟨_,rfl⟩⟩,?_⟩
  have ea := congrArg (C c) hA
  have eb := congrArg (C U) hB
  have ed := congrArg (C V) hE
  have el := congrArg (C W) hF
  change C c (arrayD f A)=C c a at ea
  change C U (i ∘ A-arrayD (i ∘ f) B)=C U b at eb
  change C V (j ∘ A-arrayD (j ∘ f) E)=C V d at ed
  change C W (q ∘ E-p ∘ B+arrayD (p ∘ i ∘ f) F)=C W l at el
  rw [HC,ha] at ea
  simp only [C,restore_add,restore_sub] at eb ed el
  change C U (i ∘ A)-C U (arrayD (i ∘ f) B)=C U b at eb
  change C V (j ∘ A)-C V (arrayD (j ∘ f) E)=C V d at ed
  change C W (q ∘ E)-C W (p ∘ B)+C W (arrayD (p ∘ i ∘ f) F)=C W l at el
  rw [ri,HU,hb] at eb
  rw [rj,HV,hd] at ed
  rw [rq,rp,HW,hl] at el
  exact Prod.ext ea (Prod.ext eb (Prod.ext ed el))

end Baxter.XYZ.Cech
