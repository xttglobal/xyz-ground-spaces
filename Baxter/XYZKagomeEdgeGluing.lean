/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCollisionGerm
import Baxter.XYZKagomeCollisionGraph
import Baxter.XYZMatchingCount

/-! Scheme-theoretic elimination of the original kagome edge identifications
in the product of the physical face charts. -/
noncomputable section
open Matrix
namespace Baxter.XYZ.Collision

variable {R : Type*} [CommRing R]
variable {x y : ℕ} [NeZero x] [NeZero y] {M : Matching x y}

def AffineFace.atColour {z : R} (f : AffineFace z) : Fin 3 → R := ![f.b,f.u,f.v]

private def swapFace {z : R} (f : AffineFace z) : AffineFace z :=
  ⟨f.b,f.v,f.u,by linear_combination f.F,by linear_combination f.G⟩

abbrev Vertices (x y : ℕ) := Cell x y × Bool

def spinEdgeIdeal {z : R} (c : Colouring x y) (F : Vertices x y → AffineFace z) : Ideal R :=
  Ideal.span (Set.range fun e : Edge x y =>
    (F (e.1,false)).atColour (c.val e) - (F (whiteEnd e,true)).atColour (c.val e))

def parameterEdgeIdeal (M : Matching x y) (t : Vertices x y → R) : Ideal R :=
  Ideal.span (Set.range fun e : Edge x y => if e ∈ M.val
    then t (e.1,false)^2-t (whiteEnd e,true)^2 else t (e.1,false)-t (whiteEnd e,true))

/-- Starting with the physical slopes in each face, two neighbouring faces
must assign the same spin to their shared edge. These equations generate
the graph ideal in the signed gap parameters on the residue-local ring. -/
theorem physical_edge_ideal_at_collision (φ : R →+* ℂ)
    (units : ∀ t : R, φ t ≠ 0 → IsUnit t)
    {z : R} (hz : φ z ≠ 0) (h1 : (φ z)^2≠1) (h9 : (φ z)^2≠9)
    (c : Honeycomb.Fibre M) (F : Vertices x y → AffineFace z) {A B : ℂ}
    (single : ∀ v, φ (F v).b=B)
    (first : ∀ v, φ (F v).u=A) (second : ∀ v, φ (F v).v=A) (distinct : B≠A) :
    spinEdgeIdeal c.val F = parameterEdgeIdeal M (fun v => (F v).gap) := by
  classical
  rw [spinEdgeIdeal,parameterEdgeIdeal,Ideal.span_range_eq_iSup,Ideal.span_range_eq_iSup]
  apply iSup_congr
  intro e
  let b := (e.1,false)
  let w := (whiteEnd e,true)
  have H := physical_collision_ideals φ units hz h1 h9 (F b) (F w)
    (single b) (single w) (first b) (second b) (first w) (second w) distinct
  have H' := (physical_collision_ideals φ units hz h1 h9 (swapFace (F b)) (swapFace (F w))
    (single b) (single w) (second b) (first b) (second w) (first w) distinct).2
  have swap (v : Vertices x y) : (swapFace (F v)).gap = -(F v).gap := by
    dsimp [swapFace,AffineFace.gap]
    abel
  rw [swap,swap,show -(F b).gap - -(F w).gap = -((F b).gap-(F w).gap) by abel,
    Ideal.span_singleton_neg] at H'
  by_cases he : e ∈ M.val
  · simp only [he,if_true,(Honeycomb.zero_iff c e).mpr he]
    exact H.1
  · rw [if_neg he]
    have hne := (Honeycomb.zero_iff c e).not.mpr he
    generalize hi : c.val.val e = i at *
    fin_cases i
    · contradiction
    · exact H.2
    · exact H'

private def representative (M : Matching x y) (c : Cycle M) : Vertices x y := Quot.out c

omit [NeZero x] [NeZero y] in
private theorem component_representative (c : Cycle M) :
    (complementGraph M).connectedComponentMk (representative M c) = c := Quot.out_eq _

def vertexRelation (M : Matching x y) (t : Vertices x y → R) (v : Vertices x y) : R :=
  t v-t (representative M ((complementGraph M).connectedComponentMk v))

def squareRelation (M : Matching x y) (t : Vertices x y → R) (c : Cycle M) : R :=
  t (representative M c)^2-t ((0,0),true)^2

/-- Elimination in arbitrary test rings yields equality of the full ideals,
including infinitesimal information at the matching collision. -/
theorem parameterEdgeIdeal_eq_cycle (M : Matching x y) (t : Vertices x y → R) :
    parameterEdgeIdeal M t =
      Ideal.span (Set.range (vertexRelation M t)) ⊔ Ideal.span (Set.range (squareRelation M t)) := by
  classical
  let I := parameterEdgeIdeal M t
  let J := Ideal.span (Set.range (vertexRelation M t)) ⊔ Ideal.span (Set.range (squareRelation M t))
  change I=J
  have hI (e : Edge x y) :
      (if e ∈ M.val then t (e.1,false)^2-t (whiteEnd e,true)^2 else t (e.1,false)-t (whiteEnd e,true)) ∈ I :=
    Ideal.subset_span ⟨e,rfl⟩
  let q := Ideal.Quotient.mk I
  let n : NodeParameters M (R ⧸ I) := ⟨q ∘ t,fun e => ⟨fun h => by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (hI e)
    simpa only [if_neg h,map_sub,sub_eq_zero,Function.comp_apply,q] using he,fun h => by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (hI e)
    simpa only [if_pos h,map_sub,map_pow,sub_eq_zero,Function.comp_apply,q] using he⟩⟩
  let c := collisionParameters M (R ⧸ I) n
  have nc (v : Vertices x y) : c.val ((complementGraph M).connectedComponentMk v) = q (t v) := rfl
  have rc (d : Cycle M) : c.val d = q (t (representative M d)) := by
    have hc := nc (representative M d)
    rw [component_representative] at hc
    exact hc
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨e,rfl⟩
    let r := Ideal.Quotient.mk J
    have hr (v : Vertices x y) : r (t v)=r (t (representative M ((complementGraph M).connectedComponentMk v))) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_left : Ideal.span (Set.range (vertexRelation M t)) ≤ J) (Ideal.subset_span ⟨v,rfl⟩))
    have hs (d : Cycle M) : r (t (representative M d))^2=r (t ((0,0),true))^2 := by
      apply sub_eq_zero.mp
      rw [←map_pow,←map_pow,←map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_right : Ideal.span (Set.range (squareRelation M t)) ≤ J) (Ideal.subset_span ⟨d,rfl⟩))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    by_cases h : e ∈ M.val
    · simp only [if_pos h,map_sub,map_pow,sub_eq_zero]
      exact (congrArg (· ^ 2) (hr _)).trans ((hs _).trans ((hs _).symm.trans (congrArg (· ^ 2) (hr _)).symm))
    · simp only [if_neg h,map_sub,sub_eq_zero]
      have hadj : (complementGraph M).Adj (e.1,false) (whiteEnd e,true) := ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩
      exact (hr _).trans ((congrArg (fun d => r (t (representative M d)))
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)).trans (hr _).symm)
  · apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨v,rfl⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (_-_) = 0
      rw [map_sub,sub_eq_zero,←nc v,rc]
    · apply Ideal.span_le.mpr
      rintro _ ⟨d,rfl⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (_^2-_^2) = 0
      rw [map_sub,map_pow,map_pow,sub_eq_zero,←rc,←nc]
      exact c.property _ _

end Baxter.XYZ.Collision
