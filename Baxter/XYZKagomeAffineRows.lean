/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAffineCover
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Excision of the two simultaneous affine charts directly on the
physical face ideal in every mixed chart of the ambient spin product. -/
noncomputable section
open Matrix MvPolynomial
namespace Baxter.XYZ

abbrev ChartRing (x y : ℕ) := MvPolynomial (Edge x y) ℂ

def chartSite {x y : ℕ} (s : Word (Edge x y)) (e : Edge x y) (b : Bool) : ChartRing x y :=
  if s e=b then 1 else X e

def chartSpin {x y : ℕ} (s : Word (Edge x y)) (t : Edge x y → ℂ) (e : Edge x y) : Spinor :=
  fun b => if s e=b then 1 else t e

def chartFaceRow {x y : ℕ} (z : ℂ) (s : Word (Edge x y)) (u : Cell x y × Bool) (p : Bool) :
    ChartRing x y :=
  let f := honeycombFace u
  ∑ j : Triple, C (rows z p j) * (chartSite s (f 0) j.1 *
    chartSite s (f 1) j.2.1 * chartSite s (f 2) j.2.2)

def chartFaceIdeal {x y : ℕ} (z : ℂ) (s : Word (Edge x y)) : Ideal (ChartRing x y) :=
  Ideal.span (Set.range (fun u : (Cell x y × Bool) × Bool => chartFaceRow z s u.1 u.2))

variable {x y : ℕ} [NeZero x] [NeZero y]

def chartProduct (s : Word (Edge x y)) (b : Bool) : ChartRing x y := ∏ e, chartSite s e b

omit [NeZero x] [NeZero y] in
private theorem evalSite (s : Word (Edge x y)) (t : Edge x y → ℂ) (e : Edge x y) (b : Bool) :
    aeval t (chartSite s e b) = chartSpin s t e b := by by_cases h : s e=b <;> simp [chartSite,chartSpin,h]

omit [NeZero x] [NeZero y] in
theorem evalChartFace (z : ℂ) (s : Word (Edge x y)) (t : Edge x y → ℂ) (u : Cell x y × Bool)
    (p : Bool) : aeval t (chartFaceRow z s u p) = (rows z *ᵥ
      tensor3 (chartSpin s t (honeycombFace u 0)) (chartSpin s t (honeycombFace u 1))
        (chartSpin s t (honeycombFace u 2))) p := by
  simp only [chartFaceRow,map_sum,map_mul,aeval_C,Matrix.mulVec,dotProduct,tensor3,evalSite]
  rfl

/-- The two chart products generate the unit ideal modulo the
physical face rows. Arbitrary positive powers may be used to clear
denominators when gluing Čech representatives. -/
theorem physical_chart_unit (z : ℂ) (hz : z^2≠1) (s : Word (Edge x y)) (n : Bool → ℕ) :
    chartFaceIdeal z s ⊔ Ideal.span (Set.range (fun b => (chartProduct s b)^(n b))) = ⊤ := by
  classical
  let I := chartFaceIdeal z s ⊔ Ideal.span (Set.range (fun b => (chartProduct s b)^(n b)))
  change I = ⊤
  apply Ideal.radical_eq_top.mp
  rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ)]
  have hzero : zeroLocus ℂ I = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t h
    have hp (u : Cell x y × Bool) : Phase z (chartSpin s t (honeycombFace u 0))
        (chartSpin s t (honeycombFace u 1)) (chartSpin s t (honeycombFace u 2)) := by
      apply (product_rows _ _ _ _).mp
      funext p
      exact (evalChartFace z s t u p).symm.trans
        (h _ ((le_sup_left : chartFaceIdeal z s ≤ I) (Ideal.subset_span ⟨(u,p),rfl⟩)))
    have hn (e : Edge x y) : chartSpin s t e ≠ 0 := by
      intro he
      have h₁ := congrFun he (s e)
      simp [chartSpin] at h₁
    have ex : ∃ b : Bool, ∀ e, chartSpin s t e b ≠ 0 := by
      rcases kagome_two_affine_charts z hz _ hn hp with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    obtain ⟨b,hb⟩ := ex
    have hf : aeval t ((chartProduct s b)^(n b)) = 0 :=
      h _ ((le_sup_right : Ideal.span _ ≤ I) (Ideal.subset_span ⟨b,rfl⟩))
    have nz : (∏ e, chartSpin s t e b) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun e _ => hb e)
    exact (pow_ne_zero (n b) nz) (by simpa only [chartProduct,map_pow,map_prod,evalSite] using hf)
  rw [hzero,vanishingIdeal_empty]

end Baxter.XYZ
