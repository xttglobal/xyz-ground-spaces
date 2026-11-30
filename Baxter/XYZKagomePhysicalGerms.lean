/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAffineRows
import Baxter.XYZKagomeEdgeGluing
import Baxter.XYZKagomeColourLift
import Baxter.XYZPhaseMoments

/-! Coordinates for the two uniform physical charts over complex test
algebras. The rows are evaluated as their trilinears. -/
noncomputable section
open MvPolynomial Matrix
namespace Baxter.XYZ.Collision

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable {x y : ℕ} [NeZero x] [NeZero y]

def firstRow (z : R) (a : Fin 3 → R) := z+a 0*a 1+a 1*a 2+a 2*a 0
def secondRow (z : R) (a : Fin 3 → R) := a 0+a 1+a 2+z*a 0*a 1*a 2

omit [NeZero x] [NeZero y] in
theorem uniform_chart_row (z : ℂ) (s p : Bool) (t : Edge x y → R) (u : Cell x y × Bool) :
    aeval t (chartFaceRow z (fun _ => s) u p) =
      if p=s then firstRow (algebraMap ℂ R z) (t ∘ honeycombFace u)
      else secondRow (algebraMap ℂ R z) (t ∘ honeycombFace u) := by
  cases s <;> cases p <;>
    simp [chartFaceRow,chartSite,rows,Fintype.sum_prod_type,firstRow,secondRow] <;> ring

theorem ordered_row_eq (z : R) (a : Fin 3 → R) (π : Equiv.Perm (Fin 3)) :
    firstRow z (a ∘ π)=firstRow z a ∧ secondRow z (a ∘ π)=secondRow z a := by
  have hs := Equiv.sum_comp π a
  have hq := Equiv.sum_comp π (fun i => (a i)^2)
  have hp := Equiv.prod_comp π a
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at hs hq
  rw [Fin.prod_univ_three,Fin.prod_univ_three] at hp
  have h2 : IsUnit (2:R) := by
    simpa only [map_ofNat] using (show IsUnit (2:ℂ) from isUnit_iff_ne_zero.mpr (by norm_num)).map (algebraMap ℂ R)
  constructor
  · apply h2.mul_right_inj.mp
    dsimp [firstRow]
    linear_combination (a (π 0)+a (π 1)+a (π 2)+a 0+a 1+a 2)*hs-hq
  · dsimp [secondRow]
    linear_combination hs+z*hp

def VertexCondition (z : R) (t : Edge x y → R) :=
  ∀ u : Cell x y × Bool, firstRow z (t ∘ honeycombFace u)=0 ∧ secondRow z (t ∘ honeycombFace u)=0

omit [NeZero x] [NeZero y] in
theorem uniform_chart_ideal (z : ℂ) (s : Bool) (t : Edge x y → R) :
    chartFaceIdeal z (fun _ => s) ≤ RingHom.ker (aeval t).toRingHom ↔
      VertexCondition (algebraMap ℂ R z) t := by
  rw [chartFaceIdeal,Ideal.span_le]
  constructor
  · intro h u
    have H (p : Bool) : aeval t (chartFaceRow z (fun _ => s) u p)=0 := h (Set.mem_range_self (u,p))
    constructor
    · simpa [uniform_chart_row] using H s
    · simpa [uniform_chart_row] using H (!s)
  · rintro h _ ⟨⟨u,p⟩,rfl⟩
    change aeval t _ = 0
    rw [uniform_chart_row]
    split_ifs
    · exact (h u).1
    · exact (h u).2

private def siteOrder (c : Colouring x y) (v : Cell x y × Bool) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun j => c.val (honeycombFace v j)) (Finite.injective_iff_bijective.mp (c.property v))

def orderedFace {z : R} (c : Colouring x y) (t : Edge x y → R) (h : VertexCondition z t)
    (v : Vertices x y) : AffineFace z := by
  let a := t ∘ honeycombFace v
  let π := (siteOrder c v).symm
  exact ⟨a (π 0),a (π 1),a (π 2),
    ((ordered_row_eq z a π).1).trans (h v).1,((ordered_row_eq z a π).2).trans (h v).2⟩

omit [NeZero x] [NeZero y] in
theorem orderedFace_at {z : R} (c : Colouring x y) (t : Edge x y → R) (h : VertexCondition z t)
    (v : Vertices x y) (j : Fin 3) :
    (orderedFace c t h v).atColour (c.val (honeycombFace v j)) = t (honeycombFace v j) := by
  have eval (i : Fin 3) : (orderedFace c t h v).atColour i =
      t (honeycombFace v ((siteOrder c v).symm i)) := by fin_cases i <;> rfl
  rw [eval]
  exact congrArg (fun i => t (honeycombFace v i)) ((siteOrder c v).symm_apply_apply j)

omit [NeZero x] [NeZero y] in
theorem orderedFace_glued {z : R} (c : Colouring x y) (t : Edge x y → R) (h : VertexCondition z t) :
    spinEdgeIdeal c (orderedFace c t h)=⊥ := by
  apply eq_bot_iff.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨e,rfl⟩
  have hb := orderedFace_at c t h (e.1,false) e.2
  have hw := orderedFace_at c t h (whiteEnd e,true) e.2
  rw [Honeycomb.black_inverse] at hw
  change (orderedFace c t h (e.1,false)).atColour (c.val e) - _ = 0
  rw [show (orderedFace c t h (e.1,false)).atColour (c.val e)=t e from hb,hw,sub_self]

omit [NeZero x] [NeZero y] in
theorem colour_vertex_condition {z : R} (c : Colouring x y) (f : AffineFace z) :
    VertexCondition z (f.atColour ∘ c.val) := by
  intro v
  have H := ordered_row_eq z f.atColour (siteOrder c v)
  exact ⟨H.1.trans f.F,H.2.trans f.G⟩

omit [NeZero x] [NeZero y] in
theorem orderedFace_residue {S : Type*} [CommRing S] (φ : R →+* S) {z : R}
    (c : Colouring x y) (t : Edge x y → R) (h : VertexCondition z t) (a : Fin 3 → S)
    (res : ∀ e,φ (t e)=a (c.val e)) (v : Vertices x y) (j : Fin 3) :
    φ ((orderedFace c t h v).atColour j)=a j := by
  obtain ⟨k,hk⟩ := (siteOrder c v).surjective j
  change c.val (honeycombFace v k)=j at hk
  rw [←hk,orderedFace_at,res]

omit [NeZero x] [NeZero y] in
/-- Glued ordered faces give a solution of all physical equations on the
shared spin variables. -/
theorem glued_vertex_condition {z : R} (c : Colouring x y) (F : Vertices x y → AffineFace z)
    (glued : ∀ e : Edge x y, (F (e.1,false)).atColour (c.val e) =
      (F (whiteEnd e,true)).atColour (c.val e)) :
    VertexCondition z (fun e : Edge x y => (F (e.1,false)).atColour (c.val e)) := by
  intro v
  have obs : (fun e : Edge x y => (F (e.1,false)).atColour (c.val e)) ∘ honeycombFace v =
      (F v).atColour ∘ siteOrder c v := by
    funext j
    rcases v with ⟨u,b⟩
    cases b
    · rfl
    · exact (glued (honeycombFace (u,true) j)).trans (by rw [Honeycomb.white_inverse]; rfl)
  rw [obs]
  have H := ordered_row_eq z (F v).atColour (siteOrder c v)
  exact ⟨H.1.trans (F v).F,H.2.trans (F v).G⟩

theorem closedPoint_colours (z : ℂ) (hz : z^2≠1) (t : Edge x y → ℂ)
    (ht : VertexCondition z t) [Fact (1<x)] [Fact (1<y)] :
    ∃ (c : Colouring x y) (f : AffineFace z), ∀ e,t e=f.atColour (c.val e) := by
  let u : Vertices x y := ((0,0),true)
  have hphase v : Phase z (slope (t (honeycombFace v 0))) (slope (t (honeycombFace v 1)))
      (slope (t (honeycombFace v 2))) := (affine_phase_iff _ _ _ _).mpr (ht v)
  have hms (v : Vertices x y) : unorderedThree (t ∘ honeycombFace v) = unorderedThree (t ∘ honeycombFace u) := by
    apply Multiset.map_injective (Option.some_injective _)
    have H := kagome_global_unordered z hz (slope ∘ t) (fun e => sectionRay_ne_zero (some (t e))) hphase v
    simpa [unorderedThree,spinRay,slope,u,Function.comp_def] using H
  obtain ⟨c,a,hc,he⟩ := kagome_colour_lift t _ hms
  let C : Colouring x y := ⟨c,hc⟩
  let f := orderedFace C t ht u
  have hr := orderedFace_residue (RingHom.id ℂ) C t ht a he u
  exact ⟨C,f,fun e => (he e).trans (hr _).symm⟩

end Baxter.XYZ.Collision
