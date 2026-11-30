/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeOrderedRootCoefficients
import Baxter.XYZKagomeNormalizationRestriction
import Baxter.XYZKagomeMatchingChartCoordinates

/-! A uniform affine cover near both smooth and colliding physical
configurations, with one independent quadratic coordinate per residual cycle. -/
noncomputable section
namespace Baxter.XYZ.Collision
open Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]

def matchingSpin (z b : ℂ) (M : Matching x y) (u : MatchingCycle M → ℂ) (j : Edge x y) : ℂ :=
  if chartBit M j=0 then b else if chartBit M j=1 then u (spinCycle M j) else pairSum z b-u (spinCycle M j)

def cycleEquation (z b u : ℂ) : Prop := u^2-pairSum z b*u+pairProd z b=0

/-- On the specified principal open the selected matching is uniquely
the singleton colour class of the anchor spin, including at a collision. -/
theorem distinguished_matching (M : Matching x y) (e : Edge x y) (c : Colouring x y) (g : Fin 3 → ℂ)
    (sep : ∀ j,j∉M.val → g (c.val j)≠g (c.val e)) : colourClass c (c.val e)=M := by
  let C := colourClass c (c.val e)
  have sub : C.val⊆M.val := by
    intro j h
    by_contra ne
    exact sep _ ne (congrArg g ((mem_colourClass c _ j).mp h))
  have card (K : Matching x y) : K.val.card=x*y := by
    let r := reference K
    have E : K.val=colourSites r.val.val 0 := by
      ext j
      simp only [colourSites,Finset.mem_filter,Finset.mem_univ,true_and,zero_iff r]
    rw [E,colour_class_card]
  exact Subtype.ext (Finset.eq_of_subset_of_card_le sub ((card M).trans (card C).symm).le)

/-- Physical points with the matching spin separated are exactly the
independent choices of one of the two remaining roots on each cycle. -/
theorem matching_chart_forward (z : ℂ) (hz : z^2≠1) (M : Matching x y) (e : Edge x y) (t : Edge x y → ℂ)
    (physical : VertexCondition z t) (sep : ∀ j,j∉M.val → t j≠t e) :
    (∀ C,cycleEquation z (t e) (t (cycleEdge M C))) ∧
      t=matchingSpin z (t e) M (fun C => t (cycleEdge M C)) := by
  obtain ⟨c,f,ht⟩ := closedPoint_colours z hz t physical
  let π := Equiv.swap (c.val e) 0
  let c' := relabel π c
  let g := f.atColour ∘ π.symm
  have hC : matchingOf c'=M := distinguished_matching M e c f.atColour (fun j hj => by simpa [←ht] using sep j hj)
  let U : Fibre M := ⟨c',hC⟩
  let bits := (fibreEquiv M).symm U
  have choices (j : Edge x y) : U.val.val j=
      (if bits (spinCycle M j) then Equiv.swap 1 2 else Equiv.refl _) (chartBit M j) :=
    (congrArg (fun a : Fibre M => a.val.val j) ((fibreEquiv M).apply_symm_apply U)).symm
  have g0 : g 0=t e := by simp [g,π,ht]
  have roots : OrderedRoots z (g 0) (g 1) (g 2) :=
    ⟨((ordered_row_eq z f.atColour π.symm).1).trans f.F,((ordered_row_eq z f.atColour π.symm).2).trans f.G⟩
  obtain ⟨sum,prod⟩ := roots_sum_prod hz roots
  rw [g0] at sum prod
  have value (j : Edge x y) : t j=g ((if bits (spinCycle M j) then Equiv.swap 1 2 else Equiv.refl _) (chartBit M j)) := by
    rw [←choices]
    exact (ht j).trans (congrArg f.atColour (π.symm_apply_apply (c.val j)).symm)
  have read (C : MatchingCycle M) : t (cycleEdge M C)=if bits C then g 2 else g 1 := by
    rw [value,(cycleEdge_spec M C).1,(cycleEdge_spec M C).2]
    cases bits C <;> simp
  constructor
  · intro C
    rw [read]
    cases bits C <;> simp [cycleEquation,←sum,←prod] <;> ring
  · funext j
    rw [value,matchingSpin,read,←sum]
    generalize chartBit M j=i
    have sw : Equiv.swap (1 : Fin 3) 2 0=0 := by decide
    fin_cases i <;> cases bits (spinCycle M j) <;> simp [←g0,sw]

end Baxter.XYZ.Collision
