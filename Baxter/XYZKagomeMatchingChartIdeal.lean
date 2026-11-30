/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeMatchingChartRows

/-! Local equality of the physical ambient-row ideal and the concrete
one-root-per-cycle equations, at every point of physical support. -/
noncomputable section
namespace Baxter.XYZ.Collision
open MvPolynomial Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]

private theorem singleton_colour (f : Fin 3 → ℂ) (h : ¬(f 0=f 1 ∧ f 1=f 2)) :
    ∃ d : Fin 3,∀ j,j≠d → f j≠f d := by
  by_cases a : f 0=f 1
  · have b : f 1≠f 2 := fun b => h ⟨a,b⟩
    exact ⟨2,fun j hj => by fin_cases j <;> grind⟩
  by_cases b : f 1=f 2
  · exact ⟨0,fun j hj => by fin_cases j <;> grind⟩
  by_cases c : f 0=f 2
  · exact ⟨1,fun j hj => by fin_cases j <;> grind⟩
  exact ⟨0,fun j hj => by fin_cases j <;> grind⟩

/-- The distinguished-matching principal opens cover every physical
affine point, including all ramification values. -/
theorem matching_charts_cover (z : ℝ) (hz : 0<z) (h1 : z<1) (t : Edge x y → ℂ)
    (physical : VertexCondition (z:ℂ) t) :
    ∃ (M : Matching x y) (e : Edge x y), e∈M.val ∧
      aeval t (matchingOpen M e)≠0 ∧ aeval t (matchingDenom (z:ℂ) e)≠0 := by
  have neq : (z:ℂ)^2≠1 := by exact_mod_cast (show z^2≠1 by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)])
  obtain ⟨c,f,ht⟩ := closedPoint_colours _ neq t physical
  have nc : ¬(f.atColour 0=f.atColour 1 ∧ f.atColour 1=f.atColour 2) := by
    rintro ⟨a,b⟩
    let u := f.atColour 2
    have F : (z:ℂ)+3*u^2=0 := by
      have H := f.F
      change (z:ℂ)+f.atColour 0*f.atColour 1+f.atColour 1*f.atColour 2+f.atColour 2*f.atColour 0=0 at H
      rw [a,b] at H
      dsimp only [u]
      linear_combination H
    have G : u*(3+(z:ℂ)*u^2)=0 := by
      have H := f.G
      change f.atColour 0+f.atColour 1+f.atColour 2+(z:ℂ)*f.atColour 0*f.atColour 1*f.atColour 2=0 at H
      rw [a,b] at H
      dsimp only [u]
      linear_combination H
    have nz : u≠0 := by intro he; rw [he] at F; simp at F; exact hz.ne' (by exact_mod_cast F)
    have nz9 : (z:ℂ)^2≠9 := by exact_mod_cast (show z^2≠9 by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)])
    apply nz9
    have h := (mul_eq_zero.mp G).resolve_left nz
    linear_combination (z:ℂ)*F-3*h
  obtain ⟨d,hd⟩ := singleton_colour f.atColour nc
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective (c.property (0,false)) d
  let e : Edge x y := honeycombFace ((0 : Cell x y),false) i
  let M := colourClass c d
  refine ⟨M,e,(mem_colourClass c d e).mpr hi,?_,?_⟩
  · simp only [matchingOpen,map_prod,map_sub,aeval_X]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have he : j∉M.val := (Finset.mem_filter.mp hj).2
    rw [ht j,ht e,show c.val e=d from hi]
    exact sub_ne_zero.mpr (hd _ (fun h => he ((mem_colourClass _ _ _).mpr h)))
  · let π := Equiv.swap (0 : Fin 3) d
    let g := f.atColour ∘ π
    have row : OrderedRoots (z:ℂ) (g 0) (g 1) (g 2) :=
      ⟨((ordered_row_eq (z:ℂ) f.atColour π).1).trans f.F,((ordered_row_eq (z:ℂ) f.atColour π).2).trans f.G⟩
    simpa [matchingDenom,g,π,ht,show c.val e=d from hi] using roots_denominator neq row

/-- The two finitely generated ideals coincide after every scalar
extension in which the matching marker and its denominator are units. -/
theorem matching_chart_ideal {R : Type*} [CommRing R] [Algebra ℂ R]
    (z : ℝ) (hz : 0<z) (h1 : z<1) (s : Bool) (M : Matching x y) (e : Edge x y)
    (φ : ChartRing x y →ₐ[ℂ] R) (u : IsUnit (φ (matchingOpen M e))) (d : IsUnit (φ (matchingDenom (z:ℂ) e))) :
    (chartFaceIdeal (z:ℂ) (fun _ => s)).map φ.toRingHom=(matchingChartIdeal (z:ℂ) M e).map φ.toRingHom := by
  let I := chartFaceIdeal (z:ℂ) (fun _ : Edge x y => s)
  let J := matchingChartIdeal (z:ℂ) M e
  let Q := J.map φ.toRingHom
  let ψ := (Ideal.Quotient.mkₐ ℂ Q).comp φ
  let t (j : Edge x y) := ψ (X j)
  have H : aeval t=ψ := by apply MvPolynomial.algHom_ext; intro j; rw [aeval_X]
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change φ p∈Q
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ψ p=0
    rw [←H]
    apply (uniform_chart_ideal (z:ℂ) s t).mpr _ hp
    apply matching_rows_imply_physical (z:ℂ) M e t
    · rw [H]
      exact d.map (Ideal.Quotient.mk Q)
    · rw [H]
      intro r hr
      change Ideal.Quotient.mk Q (φ r)=0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change φ p∈I.map φ.toRingHom
    apply (Ideal.unit_mul_mem_iff_mem _ u).mp
    rw [←map_mul]
    exact Ideal.mem_map_of_mem _ (matching_rows_in_physical z hz h1 s M e p hp)

end Baxter.XYZ.Collision
