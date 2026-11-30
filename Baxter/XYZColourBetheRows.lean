/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheVertex
import Baxter.XYZColourCrystal
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! The homogeneous polynomial transfer on the physical periodic cylinder,
including the change of gradation and the diagonal occupation signs. -/
noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb.Bethe

variable {A : Type*} [CommRing A]

def periodic (x : ℕ) [NeZero x] (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → A) :
    Matrix (BoundaryRow x) (BoundaryRow x) A := Matrix.of fun v w =>
  ∑ b : BoundaryRow x,∏ i,R (b i) (v i) (b (i+1)) (w i)

theorem periodic_scale (x : ℕ) [NeZero x] (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → A) (d : A) :
    periodic x (fun a b c j => d*R a b c j)=d^x • periodic x R := by
  ext v w
  change (∑ b : BoundaryRow x,∏ i,d*R (b i) (v i) (b (i+1)) (w i))=d^x*_
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,ZMod.card]
  exact (Finset.mul_sum ..).symm

theorem homogeneous_transfer (x : ℕ) [NeZero x] {K : Type*} [Field K] (s t : K) (ht : t≠0) :
    periodic x (vertex s t)=periodic x (homogeneousVertex s (t^6)) := by
  ext v w
  apply Finset.sum_congr rfl
  intro b _
  let g (i : ZMod x) := t^(2*(b i).val)
  have non : ∏ i,g i≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ ht)
  apply mul_left_cancel₀ non
  rw [←Finset.prod_mul_distrib]
  have e (i : ZMod x) := vertex_gauge s t (b i) (v i) (b (i+1)) (w i)
  simp_rw [show ∀ i,g i*vertex s t (b i) (v i) (b (i+1)) (w i)=
    g (i+1)*homogeneousVertex s (t^6) (b i) (v i) (b (i+1)) (w i) from e]
  rw [Finset.prod_mul_distrib]
  have shift : (∏ i : ZMod x,g (i+1))=∏ i,g i := Equiv.prod_comp (Equiv.addRight (1:ZMod x)) g
  rw [shift]

theorem periodic_point (x : ℕ) [NeZero x] (s : A) :
    periodic x (vertex s s)=(-(s^2)*(1-s^6))^x • periodic x (normalizedVertex s) := by
  simp_rw [show vertex s s=fun a b d w => (-(s^2)*(1-s^6))*normalizedVertex s a b d w from
    funext fun a => funext fun b => funext fun d => funext fun w => homogeneous_point s a b d w]
  exact periodic_scale .. 

private theorem signed_vertex (s : ℝ) (a b d w : Fin 3) : normalizedVertex s a b d w=
    (if b=w then 1 else -1)*crystalVertex s a b d w := by
  have C (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases C a with rfl|rfl|rfl <;> rcases C b with rfl|rfl|rfl <;>
    rcases C d with rfl|rfl|rfl <;> rcases C w with rfl|rfl|rfl <;>
    simp (config := {decide := true}) [normalizedVertex,crystalVertex]

private theorem parity_sum {I : Type*} (S : Finset I) (f : I → ZMod 2) :
    (signValue (∑ i ∈ S,f i):ℝ)=∏ i ∈ S,(signValue (f i):ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [signValue]
  | insert a S h ih =>
    have add (u v : ZMod 2) : signValue (u+v)=signValue u*signValue v := by
      exact (by decide : ∀ u v : ZMod 2,signValue (u+v)=signValue u*signValue v) u v
    rw [Finset.sum_insert h,Finset.prod_insert h,add,Int.cast_mul,ih]

def rowSign {x : ℕ} (v : BoundaryRow x) : ℝ := signValue (inversionParity (boundaryWord v))

theorem rowSign_square {x : ℕ} (v : BoundaryRow x) : rowSign v*rowSign v=1 := by
  unfold rowSign signValue
  split_ifs <;> norm_num

/-- On each occupation sector with all three populations even, a single
diagonal change of basis identifies the untwisted periodic signed transfer
with the positive physical transfer at the homogeneous point. -/
theorem periodic_even (x : ℕ) [NeZero x] (s : ℝ) (v w : BoundaryRow x)
    (even : ∀ a,(rowMultiplicity v a : ZMod 2)=0) :
    periodic x (normalizedVertex s) v w=rowSign v*rowSign w*crystalTransfer x s v w := by
  classical
  change (∑ b : BoundaryRow x,∏ i,normalizedVertex s (b i) (v i) (b (i+1)) (w i))=
    rowSign v*rowSign w*∑ b : BoundaryRow x,∏ i,crystalVertex s (b i) (v i) (b (i+1)) (w i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [signed_vertex]
  rw [Finset.prod_mul_distrib]
  by_cases legal : ∀ i,b i≠v i ∧ ((v i=w i ∧ b (i+1)=b i) ∨ (w i=b i ∧ b (i+1)=v i))
  · congr 1
    let F := (fillingLoopEquiv v w).symm ⟨b,legal⟩
    have par := strip_exchange_sign F
    change exchangeParity v w=inversionParity (boundaryWord v)+inversionParity (boundaryWord w)+
      ((boundaryWord v).map (fun c => if c=b 0 then (1:ZMod 2) else 0)).sum at par
    rw [boundary_occupation,even,add_zero] at par
    have P := parity_sum (Finset.univ : Finset (ZMod x)) (fun i => if v i=w i then 0 else 1)
    rw [←exchangeParity_sum,par] at P
    have add (u t : ZMod 2) : signValue (u+t)=signValue u*signValue t :=
      (by decide : ∀ u t : ZMod 2,signValue (u+t)=signValue u*signValue t) u t
    rw [add,Int.cast_mul] at P
    exact (Finset.prod_congr rfl (fun i _ => by by_cases h : v i=w i <;> simp [h,signValue])).trans P.symm
  · obtain ⟨i,hi⟩ := not_forall.mp legal
    have zero : (∏ j,crystalVertex s (b j) (v j) (b (j+1)) (w j))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [zero,mul_zero,mul_zero]

end Baxter.XYZ.Honeycomb.Bethe
