/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechSerre
import Baxter.XYZKagomeConePair
import Baxter.XYZKagomeOverlapPairing

/-! Adding a physical Koszul generator to a Čech trace. The complement
exchanges the two exterior summands, so the trace contains both crossed
terms of the exterior product. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LinearMap

private def Chain.negatives {A B : SquareZero} (f : Chain A B) : Chain A.negative B.negative where
  linear := f.linear
  commutes x := by change -B.d (f.linear x)=f.linear (-A.d x); rw [map_neg,f.commutes]

private theorem Chain.negatives_complete {A B : SquareZero} (f : Chain A B) (h : f.complete) :
    f.negatives.complete := by
  intro x y hx hy
  have h₁ : A.d x=0 := neg_eq_zero.mp hx
  have h₂ : f.linear x=B.d (-y) := by rw [map_neg]; exact hy
  obtain ⟨a,b,ha,hb⟩ := h x (-y) h₁ h₂
  refine ⟨-a,b,?_,?_⟩
  · change -A.d (-a)=x
    rw [map_neg,neg_neg,ha]
  · change f.linear (-a)+ -(B.d b)=y
    rw [map_neg,show f.linear a = -y-B.d b from eq_sub_of_add_eq hb]
    abel

private def signChain (A : DifferentialBlock) : Chain A.traceFold A.traceFold.negative where
  linear := A.sign
  commutes x := by
    change -A.sign (A.D (A.sign x))=A.sign (A.sign (A.D x))
    rw [←map_neg,←A.anti]

private theorem signChain_complete (A : DifferentialBlock) : (signChain A).complete :=
  Chain.complete_of_bijective _ ⟨fun x y h => by
    change A.sign x=A.sign y at h
    exact (A.invol x).symm.trans ((congrArg A.sign h).trans (A.invol y)),
    fun x => ⟨A.sign x,A.invol x⟩⟩

def ChartMap.folded {A B : DifferentialBlock} (f : ChartMap A B) : Chain A.fold B.fold :=
  ⟨f.map,f.chain⟩

private def ChartMap.signedRow {A B : DifferentialBlock} (f : ChartMap A B) :
    Chain A.traceFold.negative B.traceFold where
  linear := B.sign.comp f.map
  commutes x := by
    change B.sign (B.D (B.sign (f.map x))) = B.sign (f.map (-A.sign (A.D x)))
    rw [B.anti,B.invol,map_neg,map_neg,←f.signed,B.invol,f.chain]

def exteriorCone {A B : DifferentialBlock} (f : ChartMap A B) : DifferentialBlock where
  space := (SquareZero.cone f.folded).V
  D := (SquareZero.cone f.folded).d
  sign := B.sign.prodMap (-A.sign)
  square := (SquareZero.cone f.folded).square
  invol x := by
    apply Prod.ext
    · exact B.invol _
    · change -A.sign (-A.sign x.2)=x.2
      simp [A.invol]
  anti x := by
    apply Prod.ext
    · change B.sign (B.D x.1+f.map x.2) = -(B.D (B.sign x.1)+f.map (-A.sign x.2))
      rw [map_add,B.anti,f.signed,map_neg]; abel
    · change -A.sign (-A.D x.2) = -(-A.D (-A.sign x.2))
      simp [A.anti]

private def coneFoldComparison {A B : DifferentialBlock} (f : ChartMap A B) :
    Chain (exteriorCone f).traceFold (SquareZero.cone f.signedRow) where
  linear := LinearMap.id
  commutes x := by
    apply Prod.ext
    · change B.sign (B.D x.1) + B.sign (f.map x.2)=B.sign (B.D x.1+f.map x.2)
      rw [map_add]
    · change -(-A.sign (A.D x.2)) = -A.sign (-A.D x.2)
      rw [map_neg]

structure PerfectTrace (A B : DifferentialBlock) where
  chain : Chain A.traceFold B.fold.dual
  complete : chain.complete

/-- A complementary transposed row extends a perfect trace to the whole
exterior cone. The `adjoint` premise is a cochain identity verified by
homogeneous multiplication on the Laurent ring. -/
def extendTrace {A B C D : DifferentialBlock} (f : ChartMap A B) (g : ChartMap C D)
    (a : PerfectTrace A D) (b : PerfectTrace B C)
    (adjoint : ∀ x, b.chain.linear (f.map x) = g.map.dualMap (a.chain.linear x)) :
    PerfectTrace (exteriorCone f) (exteriorCone g) := by
  let β := (signChain B).thenMap b.chain.negatives
  have adj (x : A.space) : β.linear (f.signedRow.linear x) = g.folded.linear.dualMap (a.chain.negatives.linear x) := by
    change b.chain.linear (B.sign (B.sign (f.map x))) = g.map.dualMap (a.chain.linear x)
    rw [B.invol,adjoint]
  let Δ := (coneChain f.signedRow g.folded.transposeNegative a.chain.negatives β adj).thenMap
    (transposeCone C.fold D.fold g.folded)
  let E := coneFoldComparison f
  refine ⟨E.thenMap Δ,Chain.complete_comp E Δ (Chain.complete_of_bijective E Function.bijective_id) ?_⟩
  exact cone_pair_complete _ _ _ _ adj (a.chain.negatives_complete a.complete)
    (Chain.complete_comp _ _ (signChain_complete B) (b.chain.negatives_complete b.complete))

end Baxter.XYZ.Cech
