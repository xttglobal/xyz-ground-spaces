/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNegativeExteriorTest

/-! The full physical derivative of a chart Koszul cycle, in signed
exterior subset coordinates, at all six permutations of a phase. -/
noncomputable section
open MvPolynomial
namespace Baxter.XYZ
open LocalKoszul Cech Collision

variable {k x y : ℕ} (index : Fin k ≃ (Cell x y × Bool) × Bool)

def facePartialPair (z : ℂ) (t : Edge x y → ℂ) (u : Cell x y × Bool) (j : Edge x y) : RowPair :=
  (aeval t (pderiv j (chartFaceRow z (fun _ => false) u false)),
    aeval t (pderiv j (chartFaceRow z (fun _ => false) u true)))

private theorem incidence {u : Cell x y × Bool} {j : Edge x y} :
    (∃ i,honeycombFace u i=j) ↔ u=(j.1,false) ∨ u=(whiteEnd j,true) := by
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨u,b⟩ := u
    cases b
    · exact Or.inl rfl
    · exact Or.inr (Prod.ext (Honeycomb.white_inverse _ _).symm rfl)
  · rintro (rfl|rfl)
    · exact ⟨j.2,rfl⟩
    · exact ⟨j.2,Honeycomb.black_inverse j⟩

theorem facePartialPair_sample (z r : ℂ) (hr : r^2=z) (c : Colouring x y)
    (π : Equiv.Perm (Fin 3)) (u : Cell x y × Bool) (j : Edge x y) :
    facePartialPair z (sampleValues r ∘ π ∘ c.val) u j =
      if u=(j.1,false) ∨ u=(whiteEnd j,true) then rawColumns z r (π (c.val j)) else 0 := by
  let t := sampleValues r ∘ π ∘ c.val
  rw [facePartialPair,negative_partial_difference,negative_partial_difference]
  split_ifs with e
  · obtain ⟨i,hi⟩ := incidence.mpr e
    subst j
    exact full_face_jacobian z r hr c.val c.property π u i
  · have off : Function.update t j (t j+1) ∘ honeycombFace u=t ∘ honeycombFace u := by
      funext i
      exact Function.update_of_ne (fun he => e (incidence.mp ⟨i,he⟩)) _ _
    simp only [uniform_chart_row,ite_true]
    change (firstRow z (Function.update t j (t j+1) ∘ honeycombFace u)-firstRow z (t ∘ honeycombFace u),
      secondRow z (Function.update t j (t j+1) ∘ honeycombFace u)-secondRow z (t ∘ honeycombFace u))=0
    rw [off,sub_self,sub_self]; rfl

private theorem differential_pair_sum [NeZero x] [NeZero y] (z : ℂ) (t : Edge x y → ℂ) (j : Edge x y)
    (a : ExteriorArray k ℂ) (S : Finset (Fin k)) :
    arrayD (partialRow index z (fun _ => false) t j) a S=
      ∑ u,pairContract (deletionVector index a S u) (facePartialPair z t u j) := by
  let d := partialRow index z (fun _ => false) t j
  calc
    _=∑ i,signedCoordinate a S i*d i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : i∈S <;> simp [arrayTerm,signedCoordinate,insertionSign,he,d]; ring
    _=∑ p,signedCoordinate a S (index.symm p)*d (index.symm p) :=
      (Equiv.sum_comp index.symm (fun i => signedCoordinate a S i*d i)).symm
    _=_ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.sum_bool]
      simp [d,partialRow,polynomialRows,deletionVector,pairContract,facePartialPair]
      ring

theorem differential_sample_equals_jacobian [NeZero x] [NeZero y] (z r : ℂ) (hr : r^2=z) (c : Colouring x y) (π : Equiv.Perm (Fin 3))
    (j : Edge x y) (a : ExteriorArray k ℂ) (S : Finset (Fin k)) :
    arrayD (partialRow index z (fun _ => false) (sampleValues r ∘ π ∘ c.val) j) a S=
      fullJacobianFunctional z r c.val π j (deletionVector index a S) := by
  let b : Cell x y × Bool := (j.1,false)
  let w : Cell x y × Bool := (whiteEnd j,true)
  let v := rawColumns z r (π (c.val j))
  let l := deletionVector index a S
  have ne : b≠w := fun h => Bool.noConfusion (congrArg Prod.snd h)
  rw [differential_pair_sum]
  simp_rw [facePartialPair_sample z r hr c π]
  have split (u : Cell x y × Bool) :
      pairContract (l u) (if u=b∨u=w then v else 0)=
        (if u=b then pairContract (l b) v else 0)+(if u=w then pairContract (l w) v else 0) := by
    by_cases hb : u=b <;> by_cases hw : u=w <;> simp_all [pairContract]
  change (∑ u,pairContract (l u) (if u=b∨u=w then v else 0))=pairContract (l b+l w) v
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp [pairContract]; ring

theorem sample_is_point (z r : ℂ) (hr : r^2=z) (c : Colouring x y) (π : Equiv.Perm (Fin 3)) (i : Fin k) :
    aeval (sampleValues r ∘ π ∘ c.val) (polynomialRows index z (fun _ => false) i)=0 := by
  let v := (index i).1
  let P := (Equiv.ofBijective (c.val ∘ honeycombFace v) (Finite.injective_iff_bijective.mp (c.property v))).trans π
  have h : (sampleValues r ∘ π ∘ c.val) ∘ honeycombFace v=sampleValues r ∘ P := rfl
  rw [polynomialRows,uniform_chart_row]
  change (if (index i).2=false then firstRow z ((sampleValues r ∘ π ∘ c.val) ∘ honeycombFace v) else
    secondRow z ((sampleValues r ∘ π ∘ c.val) ∘ honeycombFace v))=0
  rw [h,(ordered_row_eq z (sampleValues r) P).1,(ordered_row_eq z (sampleValues r) P).2]
  split_ifs <;> simp [firstRow,secondRow,sampleValues,←hr]; ring

/-- For an affine physical Koszul cycle, constancy of the given
exterior coefficients at the six ordered points forces their vanishing. -/
theorem negative_six_coefficients_vanish [NeZero x] [NeZero y] (z r : ℂ) (hr : r^2=z) (hn : r≠0) (hz : 1-z^2≠0)
    (c : Colouring x y) (v : ExteriorArray k (ChartRing x y)) (closed : arrayD (polynomialRows index z (fun _ => false)) v=0)
    (a : ExteriorArray k ℂ) (m : ℕ) (hm : 2<m)
    (constants : ∀ π : Equiv.Perm (Fin 3),∀ S : Finset (Fin k),S.card=m →
      evaluatedExterior v (sampleValues r ∘ π ∘ c.val) S=a S) :
    ∀ S : Finset (Fin k),S.card=m → a S=0 := by
  apply signed_exterior_vanish index z r hn hz c.val a m hm
  intro S n π j
  rw [←differential_sample_equals_jacobian index z r hr c π j a S]
  let t := sampleValues r ∘ π ∘ c.val
  have H := congrFun (negative_cycle_jacobian index z (fun _ => false) t (sample_is_point index z r hr c π) v closed j) S
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans H
  by_cases hi : i∈S
  · simp [arrayTerm,hi]
  · have card : (insert i S).card=m := by rw [Finset.card_insert_of_notMem hi,n]
    simp [arrayTerm,hi,t,constants π _ card]

end Baxter.XYZ
