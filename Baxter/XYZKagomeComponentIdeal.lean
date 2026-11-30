/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomePhysicalGerms
import Baxter.XYZKagomeNormalizationComponents

noncomputable section
open MvPolynomial Baxter.XYZ.Honeycomb
namespace Baxter.XYZ.Collision

variable {x y : ℕ}

def colourDifference (c : Pinned x y) (e : Edge x y) : ChartRing x y :=
  X e-X (honeycombFace (0,false) (c.val.val e))

def componentIdeal (z : ℂ) (s : Bool) (c : Pinned x y) :=
  chartFaceIdeal z (fun _ => s) ⊔ Ideal.span (Set.range (colourDifference c))

theorem component_equations {R : Type*} [CommRing R] [Algebra ℂ R]
    (z : ℂ) (s : Bool) (c : Pinned x y) (t : Edge x y → R) :
    componentIdeal z s c ≤ RingHom.ker (aeval t).toRingHom ↔ VertexCondition (algebraMap ℂ R z) t ∧
      ∀ e, t e = t (honeycombFace (0,false) (c.val.val e)) := by
  rw [componentIdeal,sup_le_iff,uniform_chart_ideal,Ideal.span_le]
  constructor
  · rintro ⟨h,he⟩
    refine ⟨h,fun e => ?_⟩
    have H := he (Set.mem_range_self e)
    change aeval t (colourDifference c e)=0 at H
    simpa [colourDifference,sub_eq_zero] using H
  · rintro ⟨h,he⟩
    refine ⟨h,?_⟩
    rintro _ ⟨e,rfl⟩
    change aeval t (colourDifference c e)=0
    simp [colourDifference,he e]

end Baxter.XYZ.Collision
