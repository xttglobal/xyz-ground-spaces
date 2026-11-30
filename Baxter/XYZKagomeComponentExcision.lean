/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeComponentIdeal
import Baxter.XYZKagomeChartReduced
import Baxter.XYZKagomeNormalizationExcision

/-! On each simultaneous affine chart the physical ideal is the
intersection of the finitely many component ideals. This defines the
diagonal map used to glue normalized sections. -/
noncomputable section
open MvPolynomial Baxter.XYZ.Honeycomb
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]

omit [Fact (1<x)] [Fact (1<y)] [NeZero x] [NeZero y] in
theorem component_point (z : ℂ) (s : Bool) (c : Pinned x y) (t : Edge x y → ℂ) :
    t ∈ zeroLocus ℂ (componentIdeal z s c) ↔ VertexCondition z t ∧
      ∀ e, t e = t (honeycombFace (0,false) (c.val.val e)) := component_equations _ _ _ _

theorem physicalChart_component_intersection (z : ℝ) (hz : 0<z) (h1 : z<1) (s : Bool) :
    chartFaceIdeal (x:=x) (y:=y) (z:ℂ) (fun _ => s) =
      ⨅ c : Pinned x y,componentIdeal (z:ℂ) s c := by
  apply le_antisymm (le_iInf fun _ => le_sup_left) _
  intro f hf
  have radical := physical_chart_radical (x:=x) (y:=y) z hz h1 s
  rw [←radical.radical,←vanishingIdeal_zeroLocus_eq_radical (K:=ℂ)]
  intro t ht
  have H : VertexCondition (z:ℂ) t := (uniform_chart_ideal (z:ℂ) s t).mp ht
  have hsq : z^2<1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)]
  obtain ⟨u,g,hu⟩ := closedPoint_colours (z:ℂ) (by exact_mod_cast hsq.ne) t H
  obtain ⟨⟨c,π⟩,hπ⟩ := (pinColours x y).symm.surjective u
  have eq (e : Edge x y) : π (c.val.val e)=u.val e :=
    congrArg (fun C : Colouring x y => C.val e) hπ
  have hc : t ∈ zeroLocus ℂ (componentIdeal (z:ℂ) s c) := by
    apply (component_point _ _ _ _).mpr
    refine ⟨H,fun e => ?_⟩
    rw [hu e,hu (honeycombFace (0,false) _),←eq,←eq,c.property]
  exact hc f ((Ideal.mem_iInf.mp hf) c)

end Baxter.XYZ.Collision
