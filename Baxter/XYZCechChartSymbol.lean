/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechSpinSymbol
import Baxter.XYZKagomeChartAugmentation

noncomputable section
open MvPolynomial
namespace Baxter.XYZ.Cech

/-- For a Laurent polynomial supported in the finite affine chart,
read its nonnegative exponents in the chart polynomial ring. -/
def finitePolynomial {J : Type} [Fintype J] : Laurent J →ₗ[ℂ] MvPolynomial J ℂ :=
  Finsupp.lsum ℂ (fun k => LinearMap.toSpanSingleton ℂ _ (∏ j : J, X j ^ (k j).toNat))

theorem finitePolynomial_single {J : Type} [Fintype J] (k : Monomial J) :
    finitePolynomial (Finsupp.single k 1) = ∏ j : J, (X j : MvPolynomial J ℂ) ^ (k j).toNat := by
  simp [finitePolynomial]

variable {x y : ℕ} [NeZero x] [NeZero y]

/-- Passing from the exterior-zero ambient section to its physical
covector commutes with dehomogenization on the finite spin chart. -/
theorem finiteSymbol_chart (a : Supported (closedBox (fun _ : Edge x y => 1))) :
    chartAugmentation (fun _ => false) (spinSymbol (physicalSymbol a.val)) = finitePolynomial a.val := by
  classical
  conv_rhs => rw [←spinSection_recovers a]
  simp only [spinSection,chartAugmentation,spinSymbol,map_sum,map_mul,map_prod,aeval_C,aeval_X,symbol_coeff,
    map_smul,finitePolynomial_single,Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  cases h : w j <;> simp [chartSite,wordPower,h]

end Baxter.XYZ.Cech
