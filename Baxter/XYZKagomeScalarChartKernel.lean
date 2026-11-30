/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeChartReduced
import Baxter.XYZKagomeRestrictionKernel
import Baxter.XYZKagomeChartAugmentation
import Baxter.XYZKagomeRefinementSymbols

/-! Polynomial row expressions for a ground covector that
vanishes on all normalized colouring components. -/
noncomputable section
namespace Baxter.XYZ.Cech
open Collision MvPolynomial

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]

/-- The restriction kernel has a scalar Koszul nullhomotopy on either
simultaneous chart, expressed in the physical ambient row coordinates. -/
theorem scalar_chart_rows (z : ℝ) (hz : 0<z) (h1 : z<1) (s : Bool) (l : Covector x y)
    (zero : normalizedRestriction x y z l=0) :
    ∃ p : PhysicalRowIndex x y → ChartRing x y,
      ∑ i,p i*rowAt x y (z:ℂ) s i=chartAugmentation (fun _ => s) (spinSymbol l) := by
  apply Ideal.mem_span_range_iff_exists_fun.mp
  change chartAugmentation (fun _ => s) (spinSymbol l)∈chartFaceIdeal (z:ℂ) (fun _ => s)
  have rad := physical_chart_radical (x:=x) (y:=y) z hz h1 s
  rw [←rad.radical,←vanishingIdeal_zeroLocus_eq_radical (K:=ℂ)]
  intro t ht
  rw [eval_chartAugmentation]
  have vanish : l∈(kagomePhaseSpan x y z).dualAnnihilator :=
    (normalizedRestriction_ker (x:=x) (y:=y) z hz) ▸ (show l∈LinearMap.ker (normalizedRestriction x y z) from zero)
  rw [Submodule.mem_dualAnnihilator] at vanish
  apply vanish
  have neq : (z:ℂ)^2≠1 := by exact_mod_cast (show z^2≠1 by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)])
  obtain ⟨c,f,he⟩ := closedPoint_colours _ neq t ((uniform_chart_ideal (z:ℂ) s t).mp ht)
  let a (i : Fin 3) (b : Bool) : ℂ := if s=b then 1 else f.atColour i
  apply Submodule.subset_span
  refine ⟨c.val,a,c.property,?_,congrArg productVector (funext (fun j => funext (fun b => by simp [chartSpin,a,he])))⟩
  have F₀ := f.F
  have G₀ := f.G
  change (z:ℂ)+f.atColour 0*f.atColour 1+f.atColour 1*f.atColour 2+f.atColour 2*f.atColour 0=0 at F₀
  change f.atColour 0+f.atColour 1+f.atColour 2+(z:ℂ)*f.atColour 0*f.atColour 1*f.atColour 2=0 at G₀
  cases s <;> constructor <;> simp [a,F,G] <;> first | linear_combination F₀ | linear_combination G₀

end Baxter.XYZ.Cech
