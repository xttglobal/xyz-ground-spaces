/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRawSquare
import Baxter.XYZKagomeRefinementExterior

noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ PhysicalRowIndex x y)
variable [NeZero x] [NeZero y]

/-- The overlap primitive carries a minus sign in the cone of the
restriction map from cubical sections to the two simultaneous charts. -/
def positiveSquare (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y) : RawSquare n k :=
  (0, exteriorScalar (finiteLaurent e f),exteriorScalar (reciprocalLaurent e g),
    exteriorLinear (fun i => -overlapLaurentMap e (p (index i))))

def positiveSquareInput (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y) :
    SpinCell → RawSquare n k :=
  constantVertex (positiveSquare e index f g p)

omit [NeZero x] [NeZero y] in
theorem rawD_zero (z : ℂ) : rawD e index z (0 : RawArray n k)=0 := by
  funext s
  simp [rawD,arrayD,arrayTerm]

omit [NeZero x] [NeZero y] in
theorem squareD_zero (z : ℂ) : squareD e index z (0 : RawSquare n k)=0 := by
  change (rawD e index z 0, 0-rawD e index z 0, 0-rawD e index z 0,0-0+rawD e index z 0)=_
  rw [rawD_zero]
  simp

theorem positiveSquare_d (z : ℂ) (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y)
    (h : (physicalTwoOpen x y z 1).totalD (twoOpenRepresentative x y z f g p)=0) (c : SpinCell) :
    squareD e index z (positiveSquareInput e index f g p c)=0 := by
  by_cases hc : none∈c
  · simp only [positiveSquareInput,constantVertex,if_pos hc,squareD_zero]
  have hs : (∑ i,rawRows e index z i * (-overlapLaurentMap e (p (index i))))=finiteLaurent e f-reciprocalLaurent e g := by
    simp only [rawRows,mul_neg,Finset.sum_neg_distrib]
    rw [show (∑ i,chartLaurentMap e false (rowAt x y z false (index i))*overlapLaurentMap e (p (index i)))=
      ∑ i,overlapLaurentMap e (p i)*chartLaurentMap e false (rowAt x y z false i) from
        (by simpa only [mul_comm] using index.sum_comp (fun i =>
          overlapLaurentMap e (p i)*chartLaurentMap e false (rowAt x y z false i))),←closed_laurent_transition e z f g p h]
    abel
  simp only [positiveSquareInput,constantVertex,if_neg hc,positiveSquare,squareD,rawD,scalar_arrayD,
    linear_arrayD,hs,exteriorScalar_sub,sub_zero]
  refine Prod.ext (rawD_zero e index z) (Prod.ext rfl (Prod.ext rfl ?_))
  change _-(_ : RawArray n k)+(_-_)=0
  abel

theorem positiveSquare_cubical (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y) (c : SpinCell) :
    cellBoundary (positiveSquareInput e index f g p) c=0 :=
  constantVertex_closed _ _

theorem positiveSquare_grade (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y) (c : SpinCell)
    (hc : cellDegree c≠0) : positiveSquareInput e index f g p c=0 :=
  constantVertex_degree _ _ hc

theorem positiveSquare_exterior (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y) (c : SpinCell) :
    let V := positiveSquareInput e index f g p c
    V.1=0 ∧ (∀ s,s≠∅ → V.2.1 s=0 ∧ V.2.2.1 s=0) ∧ (∀ s,s.card≠1 → V.2.2.2 s=0) := by
  by_cases hc : none∈c
  · simp [positiveSquareInput,constantVertex,hc]
  · simp only [positiveSquareInput,constantVertex,if_neg hc,positiveSquare]
    exact ⟨trivial,fun s hs => ⟨if_neg hs,if_neg hs⟩,fun s hs => if_neg hs⟩

omit [NeZero x] [NeZero y] in
theorem squareAllowed_zero (c : Fin n → Option Bool) : squareAllowed e index c (0 : RawSquare n k) := by
  have hz (t : Fin n → Option Bool) : rawAllowed e index t 0 := fun _ => (cellLaurent _ _).zero_mem
  exact ⟨hz _,hz _,hz _,hz _⟩

theorem positiveSquare_allowed (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y)
    (c : Fin n → Option Bool) : squareAllowed e index c (positiveSquareInput e index f g p (List.ofFn c)) := by
  by_cases hc : none∈List.ofFn c
  · simp only [positiveSquareInput,constantVertex,if_pos hc,squareAllowed_zero]
  simp only [positiveSquareInput,constantVertex,if_neg hc]
  have htw : spinTwist e index ∅=(fun _ : Fin n => 1) := by funext i; simp [spinTwist]
  refine ⟨fun _ => (cellLaurent _ _).zero_mem,?_,?_,fun _ => torus_refined_regular _ _⟩
  · intro s
    change (exteriorScalar (finiteLaurent e f) s).coeff∈_
    by_cases hs : s=∅
    · subst s
      simpa [exteriorScalar,htw] using finite_refined_regular e f c
    · simp [exteriorScalar,hs]
  · intro s
    change (exteriorScalar (reciprocalLaurent e g) s).coeff∈_
    by_cases hs : s=∅
    · subst s
      simpa [exteriorScalar,htw] using reciprocal_refined_regular e g c
    · simp [exteriorScalar,hs]

theorem positiveSquare_endpoint (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y) :
    finitePolynomial (nameLaurent e ((positiveSquareInput e index f g p (List.replicate n (some false))).2.1 ∅).coeff)=f := by
  simpa [positiveSquareInput,positiveSquare,exteriorScalar,constantVertex] using refined_endpoint e f

theorem normalized_square_input [Fact (1<x)] [Fact (1<y)] {z : ℝ} (hz : 0<z) (h1 : z<1)
    {a : Fin 4 → ℂ} (ha : Function.Injective a) (A : ∀ k,Collision.Arc z (a k))
    (l : Collision.Normalized x y z) (hl : l∈LinearMap.ker (Collision.obstructionMap x y z hz A)) :
    ∃ V : SpinCell → RawSquare n k,
      (∀ c,squareD e index z (V c)=0) ∧ (∀ c,cellBoundary V c=0) ∧
      (∀ c,cellDegree c≠0 → V c=0) ∧ (∀ c,squareAllowed e index c (V (List.ofFn c))) ∧
      (∀ c,(V c).1=0 ∧ (∀ s,s≠∅ → (V c).2.1 s=0 ∧ (V c).2.2.1 s=0) ∧
        (∀ s,s.card≠1 → (V c).2.2.2 s=0)) ∧
      (∀ c : Honeycomb.Pinned x y,Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c)
        (finitePolynomial (nameLaurent e ((V (List.replicate n (some false))).2.1 ∅).coeff)) =
        Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c) (Collision.componentSection false (l c))) := by
  obtain ⟨f,g,p,h,hf,_⟩ := Collision.normalized_twoOpen_representatives hz h1 ha A l hl
  refine ⟨positiveSquareInput e index f g p,positiveSquare_d e index z f g p h,positiveSquare_cubical e index f g p,
    positiveSquare_grade e index f g p,positiveSquare_allowed e index f g p,positiveSquare_exterior e index f g p,?_⟩
  simpa only [positiveSquare_endpoint] using hf

end Baxter.XYZ.Cech
