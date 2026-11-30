/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationJets
import Baxter.XYZCubeSpan

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision

/-- A Taylor-coefficient vector of the separately symmetric physical product. -/
def moments (m i : ℕ) (v : Fin 3 → Disc) (j : Box m) : ℂ :=
  PowerSeries.coeff i (v 0^j.1.val * v 1^j.2.1.val * v 2^j.2.2.val)

def formalPhase (z : ℂ) (v : Fin 3 → Disc) : Prop :=
  PowerSeries.C z+v 0*v 1+v 1*v 2+v 2*v 0=0 ∧ v 0+v 1+v 2+PowerSeries.C z*v 0*v 1*v 2=0

theorem moments_mem_cube (m i : ℕ) (v : Fin 3 → Disc) (z : ℂ) (h : formalPhase z v) :
    moments m i v ∈ cubeSpace z m := by
  intro a ha b hb c hc
  let X := v 0
  let Y := v 1
  let T := v 2
  have F := h.1
  have G := h.2
  change PowerSeries.C z + X*Y+Y*T+T*X=0 at F
  change X+Y+T+PowerSeries.C z*X*Y*T=0 at G
  have f : PowerSeries.C z*(X^a*Y^b*T^c) + X^a*Y^(b+1)*T^(c+1) +
      X^(a+1)*Y^b*T^(c+1) + X^(a+1)*Y^(b+1)*T^c = 0 := by linear_combination (X^a*Y^b*T^c)*F
  have g : PowerSeries.C z*(X^(a+1)*Y^(b+1)*T^(c+1)) + X^(a+1)*Y^b*T^c +
      X^a*Y^(b+1)*T^c + X^a*Y^b*T^(c+1) = 0 := by linear_combination (X^a*Y^b*T^c)*G
  have f' := congrArg (PowerSeries.coeff i) f
  have g' := congrArg (PowerSeries.coeff i) g
  simp only [map_add, map_zero,PowerSeries.coeff_C_mul] at f' g'
  simp only [readBox,indexBox,moments,Fin.val_ofNat]
  simp only [Nat.mod_eq_of_lt (show a < m+1 by omega),Nat.mod_eq_of_lt (show a+1 < m+1 by omega),
    Nat.mod_eq_of_lt (show b < m+1 by omega),Nat.mod_eq_of_lt (show b+1 < m+1 by omega),
    Nat.mod_eq_of_lt (show c < m+1 by omega),Nat.mod_eq_of_lt (show c+1 < m+1 by omega)]
  exact ⟨f',g'⟩

/-- Taylor evaluation is defined on the restricted physical space, since its
coefficient vectors belong to the span of the point-evaluation vectors. -/
def sectionMoment (m i : ℕ) (hm : 0 < m) (v : Fin 3 → Disc) (z : ℝ) (hz : 0 < z)
    (h : formalPhase z v) : affineSpan z m :=
  ⟨moments m i v, (symmetric_cube_classification z hz m hm).1 ▸ moments_mem_cube m i v z h⟩

/-- Ordinary affine trivariate polynomials act as physical covectors in the box
of tridegree m after the three exponents are read as down-spin counts. -/
def polynomialFunctional (m : ℕ) (f : Poly) : Module.Dual ℂ (Box m → ℂ) :=
  ∑ d ∈ f.support, f.coeff d • LinearMap.proj (indexBox m (d 0) (d 1) (d 2))

theorem polynomial_moment (m i : ℕ) (v : Fin 3 → Disc) (f : Poly) (hf : Bounded m f) :
    polynomialFunctional m f (moments m i v) = PowerSeries.coeff i (expansion v f) := by
  rw [expansion,MvPolynomial.aeval_def,MvPolynomial.eval₂_eq',map_sum]
  unfold polynomialFunctional
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have h (j : Fin 3) : d j < m+1 := Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf j hd).trans (hf j))
  simp only [moments,indexBox, Fin.val_ofNat,Nat.mod_eq_of_lt (h _), Fin.prod_univ_three]
  change _ = PowerSeries.coeff i (PowerSeries.C (f.coeff d) * _)
  rw [PowerSeries.coeff_C_mul]

end Baxter.XYZ.Collision
