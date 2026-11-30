/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeMatchingChartPoints
import Baxter.XYZKagomeChartReduced

/-! Equations in the ambient spin coordinates on each distinguished
matching chart. The physical ideal is reduced on the original chart. -/
noncomputable section
namespace Baxter.XYZ.Collision
open MvPolynomial Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]

def matchingOpen (M : Matching x y) (e : Edge x y) : ChartRing x y :=
  ∏ j ∈ Finset.univ.filter (·∉M.val),(X j-X e)

def matchingDenom (z : ℂ) (e : Edge x y) : ChartRing x y := 1-C z*X e^2
def matchingSumNum (z : ℂ) (e : Edge x y) : ChartRing x y := X e*C (z^2-1)
def matchingProdNum (z : ℂ) (e : Edge x y) : ChartRing x y := X e^2-C z

def matchingSiteRow (z : ℂ) (M : Matching x y) (e j : Edge x y) : ChartRing x y :=
  let u := X (cycleEdge M (spinCycle M j))
  if chartBit M j=0 then X j-X e else if chartBit M j=1 then X j-u
  else matchingDenom z e*(X j+u)-matchingSumNum z e

def matchingCycleRow (z : ℂ) (M : Matching x y) (e : Edge x y) (a : MatchingCycle M) : ChartRing x y :=
  let u := X (cycleEdge M a)
  matchingDenom z e*u^2-matchingSumNum z e*u+matchingProdNum z e

def matchingChartIdeal (z : ℂ) (M : Matching x y) (e : Edge x y) : Ideal (ChartRing x y) :=
  Ideal.span (Set.range (matchingSiteRow z M e) ∪ Set.range (matchingCycleRow z M e))

private theorem physical_point_rows (z : ℂ) (hz : z^2≠1) (M : Matching x y) (e : Edge x y) (t : Edge x y → ℂ)
    (h : VertexCondition z t) (op : aeval t (matchingOpen M e)≠0) :
    matchingChartIdeal z M e ≤ RingHom.ker (aeval t).toRingHom := by
  have sep (j : Edge x y) (hj : j∉M.val) : t j≠t e := by
    intro eq
    apply op
    simp only [matchingOpen,map_prod,map_sub,aeval_X]
    exact Finset.prod_eq_zero (s:=Finset.univ.filter (fun l : Edge x y => l∉M.val)) (i:=j) (f:=fun l => t l-t e) (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩) (sub_eq_zero.mpr eq)
  obtain ⟨quads,spins⟩ := matching_chart_forward z hz M e t h sep
  have D : 1-z*(t e)^2≠0 := by
    obtain ⟨c,g,hg⟩ := closedPoint_colours z hz t h
    let π := Equiv.swap (0 : Fin 3) (c.val e)
    let T := g.atColour ∘ π
    have roots : OrderedRoots z (T 0) (T 1) (T 2) :=
      ⟨((ordered_row_eq z g.atColour π).1).trans g.F,((ordered_row_eq z g.atColour π).2).trans g.G⟩
    simpa [T,π,hg] using roots_denominator hz roots
  apply Ideal.span_le.mpr
  rintro _ (⟨j,rfl⟩|⟨a,rfl⟩)
  · change aeval t (matchingSiteRow z M e j)=0
    have H := congrFun spins j
    dsimp only [matchingSpin] at H
    by_cases h0 : chartBit M j=0
    · simpa [matchingSiteRow,h0,sub_eq_zero] using (show t j=t e by simpa [h0] using H)
    by_cases h1 : chartBit M j=1
    · simpa [matchingSiteRow,h0,h1,sub_eq_zero] using (show t j=t (cycleEdge M (spinCycle M j)) by simpa [h0,h1] using H)
    · simp only [matchingSiteRow,h0,h1,if_false,matchingDenom,matchingSumNum,map_sub,map_mul,map_add,map_one,map_pow,aeval_X,aeval_C]
      simp only [h0,h1,if_false,pairSum] at H
      change (1-z*(t e)^2)*(t j+t (cycleEdge M (spinCycle M j)))-t e*(z^2-1)=0
      have eq : t j+t (cycleEdge M (spinCycle M j))=t e*(z^2-1)/(1-z*(t e)^2) := by rw [H,sub_add_cancel]
      linear_combination (eq_div_iff D).mp eq
  · change aeval t (matchingCycleRow z M e a)=0
    simp only [matchingCycleRow,matchingDenom,matchingSumNum,matchingProdNum,map_sub,map_mul,map_add,map_one,map_pow,aeval_X,aeval_C]
    have H := quads a
    unfold cycleEquation pairSum pairProd at H
    let u := t (cycleEdge M a)
    change (1-z*(t e)^2)*u^2-t e*(z^2-1)*u+((t e)^2-z)=0
    have c₁ := (div_mul_cancel₀ (t e*(z^2-1)) D)
    have c₂ := (div_mul_cancel₀ ((t e)^2-z) D)
    change u^2-(t e*(z^2-1)/(1-z*(t e)^2))*u+((t e)^2-z)/(1-z*(t e)^2)=0 at H
    linear_combination (1-z*(t e)^2)*H+u*c₁-c₂

/-- Multiplication by the explicit open marker sends every graph or
cycle equation into the original physical ideal, including at collisions. -/
theorem matching_rows_in_physical (z : ℝ) (hz : 0<z) (h1 : z<1) (s : Bool)
    (M : Matching x y) (e : Edge x y) (p : ChartRing x y) (hp : p∈matchingChartIdeal (z:ℂ) M e) :
    matchingOpen M e*p∈chartFaceIdeal (z:ℂ) (fun _ => s) := by
  have rad := physical_chart_radical (x:=x) (y:=y) z hz h1 s
  rw [←rad.radical,←vanishingIdeal_zeroLocus_eq_radical (K:=ℂ)]
  intro t ht
  rw [map_mul]
  by_cases ho : aeval t (matchingOpen M e)=0
  · exact mul_eq_zero_of_left ho _
  have neq : (z:ℂ)^2≠1 := by exact_mod_cast (show z^2≠1 by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)])
  exact mul_eq_zero_of_right _ (physical_point_rows _ neq M e t ((uniform_chart_ideal _ s t).mp ht) ho hp)

/-- A ring-valued solution of the graph and cycle equations, at a unit
denominator, satisfies the original physical equations scheme-theoretically. -/
theorem matching_rows_imply_physical {R : Type*} [CommRing R] [Algebra ℂ R]
    (z : ℂ) (M : Matching x y) (e : Edge x y) (t : Edge x y → R)
    (reg : IsUnit (aeval t (matchingDenom z e))) (h : matchingChartIdeal z M e ≤ RingHom.ker (aeval t).toRingHom) :
    VertexCondition (algebraMap ℂ R z) t := by
  let b := t e
  let Z := algebraMap ℂ R z
  let D := 1-Z*b^2
  let d : Rˣ := reg.unit
  have ed : (d : R)=D := by simp [d,D,Z,b,matchingDenom]
  let S : R := ↑d⁻¹*(b*(Z^2-1))
  let P : R := ↑d⁻¹*(b^2-Z)
  have hs : D*S=b*(Z^2-1) := by rw [←ed]; simp [S,←mul_assoc]
  have hp : D*P=b^2-Z := by rw [←ed]; simp [P,←mul_assoc]
  have regular : Function.Injective (D*·) := (ed ▸ d.isUnit).mul_right_injective
  let u (C : MatchingCycle M) := t (cycleEdge M C)
  have quad (C : MatchingCycle M) : u C^2-S*u C+P=0 := by
    have he := h (Ideal.subset_span (Or.inr (Set.mem_range_self C)))
    change aeval t (matchingCycleRow z M e C)=0 at he
    simp only [matchingCycleRow,matchingDenom,matchingSumNum,matchingProdNum,map_sub,map_mul,map_add,map_one,map_pow,aeval_X,aeval_C] at he
    change D*u C^2-b*(Z^2-1)*u C+(b^2-Z)=0 at he
    apply regular
    dsimp only
    rw [mul_zero]
    linear_combination he-u C*hs+hp
  have eq : t=matchingCoordinates M b S u := by
    funext j
    have he := h (Ideal.subset_span (Or.inl (Set.mem_range_self j)))
    change aeval t (matchingSiteRow z M e j)=0 at he
    by_cases a : chartBit M j=0
    · simpa [matchingCoordinates,matchingSiteRow,a,b,sub_eq_zero] using he
    by_cases c : chartBit M j=1
    · simpa [matchingCoordinates,matchingSiteRow,a,c,u,sub_eq_zero] using he
    · simp only [matchingSiteRow,a,c,if_false,matchingDenom,matchingSumNum,map_sub,map_mul,map_one,map_pow,map_add,aeval_X,aeval_C] at he
      change D*(t j+u (spinCycle M j))-b*(Z^2-1)=0 at he
      simp only [matchingCoordinates,a,c,if_false]
      apply regular
      linear_combination he-hs
  rw [eq]
  obtain ⟨hf,hg⟩ := residual_coefficients Z b S P regular hs hp
  exact matching_coordinates_physical M Z b S P u hf hg quad

end Baxter.XYZ.Collision
