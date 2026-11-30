/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNegativePhaseSections
import Baxter.XYZKagomeNegativeCycleVanishing
import Baxter.XYZKagomeChartReduced

/-! The reduction of the complementary exterior class on the
finite simultaneous spin chart. -/
noncomputable section
namespace Baxter.XYZ.Cech
open MvPolynomial Collision LocalKoszul

variable {n k x y : ℕ} [NeZero x] [NeZero y] (e : Fin n ≃ Edge x y)
variable (index : Fin k ≃ (Cell x y × Bool) × Bool)

private theorem sample_phase (z r : ℂ) (hr : r^2=z) (π : Equiv.Perm (Fin 3)) :
    firstRow z (sampleValues r ∘ π)=0 ∧ secondRow z (sampleValues r ∘ π)=0 := by
  rw [(ordered_row_eq z (sampleValues r) π).1,(ordered_row_eq z (sampleValues r) π).2]
  simp [firstRow,secondRow,sampleValues,←hr]; ring

private theorem three_read (t : Fin 3 → ℂ) : ![t 0,t 1,t 2]=t := by
  funext i; fin_cases i <;> rfl

/-- The signed exterior component of every total cycle in
exterior size x*y vanishes after reduction by the physical polynomials. -/
theorem negative_physical_reduction [Fact (1<x)] [Fact (1<y)] (z : ℝ) (hz : 0<z) (h1 : z<1) {q : ℤ}
    (v : (physicalColumns e index (z:ℂ)).totalCycles q) (p : ℕ) (S : Finset (Fin k)) (hs : S.card=x*y) :
    vertexExterior e index false z (v.val (p+1)) S ∈ chartFaceIdeal (z:ℂ) (fun _ => false) := by
  let A := vertexExterior e index false z (v.val (p+1))
  have closed : arrayD (polynomialRows index z (fun _ => false)) A=0 := vertex_cycle e index false z v p
  have hsq : z^2<1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)]
  have neq : (z:ℂ)^2≠1 := by exact_mod_cast hsq.ne
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (z:ℂ) (by decide : 0<2)
  have nr : r≠0 := by rintro rfl; simp at hr; exact hz.ne' (by exact_mod_cast hr.symm)
  have hm : 2<x*y := calc
    2<2*2 := by decide
    _≤x*y := Nat.mul_le_mul (Fact.out : 1<x) (Fact.out : 1<y)
  change A S∈chartFaceIdeal (z:ℂ) (fun _ => false)
  have radical := physical_chart_radical (x:=x) (y:=y) z hz h1 false
  rw [←radical.radical,←vanishingIdeal_zeroLocus_eq_radical (K:=ℂ)]
  intro t ht
  have H : VertexCondition (z:ℂ) t := (uniform_chart_ideal (z:ℂ) false t).mp ht
  obtain ⟨c,f,hf⟩ := closedPoint_colours _ neq t H
  let base := sampleValues r
  let a : ExteriorArray k ℂ := evaluatedExterior A (base ∘ c.val)
  have constant (T : Finset (Fin k)) (hT : T.card=x*y) (u : Fin 3 → ℂ)
      (h : firstRow (z:ℂ) u=0 ∧ secondRow (z:ℂ) u=0) :
      aeval (u ∘ c.val) (A T)=a T := by
    obtain ⟨b,hb⟩ := negative_component_constant e index z hz h1 v (p+1) T hT c
    have take (g : Fin 3 → ℂ) (hg : firstRow (z:ℂ) g=0 ∧ secondRow (z:ℂ) g=0) :
        aeval (g ∘ c.val) (A T)=b := by
      have eq := hb (g 0) (g 1) (g 2) hg
      rw [three_read] at eq
      exact eq
    exact (take u h).trans (take base (sample_phase _ r hr (Equiv.refl _))).symm
  have six (π : Equiv.Perm (Fin 3)) (T : Finset (Fin k)) (hT : T.card=x*y) :
      evaluatedExterior A (base ∘ π ∘ c.val) T=a T :=
    constant T hT (base ∘ π) (sample_phase _ r hr π)
  have zero := negative_six_coefficients_vanish index (z:ℂ) r hr nr (sub_ne_zero.mpr neq.symm) c A closed a (x*y) hm six S hs
  rw [show t=f.atColour ∘ c.val from funext hf]
  exact (constant S hs f.atColour ⟨f.F,f.G⟩).trans zero

end Baxter.XYZ.Cech
