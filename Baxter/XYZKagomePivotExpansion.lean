/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeMatchingPivots
import Baxter.XYZKagomeTriangularRegular
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Expansion of the distinguished matching equations in the pivot
variable, before localization or quotienting. -/
noncomputable section
namespace Baxter.XYZ.Collision
open MvPolynomial Honeycomb LocalKoszul

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]

abbrev OtherSites (j : Edge x y) := MvPolynomial {l : Edge x y // l≠j} ℂ

def expandSite (j : Edge x y) : ChartRing x y ≃ₐ[ℂ] Polynomial (OtherSites j) :=
  (MvPolynomial.renameEquiv ℂ (Equiv.optionSubtypeNe j).symm).trans (MvPolynomial.optionEquivLeft ℂ _)

omit [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)] in
private theorem pivot_self (j : Edge x y) : expandSite j (X j)=Polynomial.X := by
  simp [expandSite,MvPolynomial.renameEquiv_apply]

omit [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)] in
private theorem pivot_other (j l : Edge x y) (hl : l≠j) :
    expandSite j (X l)=Polynomial.C (X (⟨l,hl⟩ : {l : Edge x y // l≠j})) := by
  simp [expandSite,MvPolynomial.renameEquiv_apply,Equiv.optionSubtypeNe_symm_of_ne hl]

omit [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)] in
private theorem pivot_scalar (j : Edge x y) (a : ℂ) :
    expandSite j (C a)=Polynomial.C (C a) := (expandSite j).commutes a

omit [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)] in
private theorem constant_denoms (z : ℂ) (e j : Edge x y) (ej : e≠j) :
    ∃ d n p : OtherSites j,
      expandSite j (matchingDenom z e)=Polynomial.C d ∧ expandSite j (matchingSumNum z e)=Polynomial.C n ∧
        expandSite j (matchingProdNum z e)=Polynomial.C p := by
  let b : OtherSites j := X ⟨e,ej⟩
  refine ⟨1-C z*b^2,b*C (z^2-1),b^2-C z,?_⟩
  simp [matchingDenom,matchingSumNum,matchingProdNum,pivot_other j e ej,pivot_scalar,b]

theorem pivot_previous_constant (z : ℂ) (M : Matching x y) (e j l : Edge x y)
    (ej : e≠j) (lj : l≠j) (h : ¬isCyclePivot M j ∨ isCyclePivot M l) :
    ∃ a : OtherSites j,expandSite j (pivotEquation z M e l)=Polynomial.C a := by
  obtain ⟨d,n,p,ed,en,ep⟩ := constant_denoms z e j ej
  let b : OtherSites j := X ⟨e,ej⟩
  let a : OtherSites j := X ⟨l,lj⟩
  by_cases hl : isCyclePivot M l
  · refine ⟨d*a^2-n*a+p,?_⟩
    simp [pivotEquation,hl,matchingCycleRow,show cycleEdge M (spinCycle M l)=l from hl,
      pivot_other j l lj,ed,en,ep,a]
  · have ne : cycleEdge M (spinCycle M l)≠j := fun eq => h.elim
      (fun hj => hj (eq ▸ isCyclePivot_cycleEdge M (spinCycle M l))) (fun he => hl he)
    let u : OtherSites j := X ⟨cycleEdge M (spinCycle M l),ne⟩
    refine ⟨if chartBit M l=0 then a-b else if chartBit M l=1 then a-u else d*(a+u)-n,?_⟩
    split_ifs <;> simp_all [pivotEquation,matchingSiteRow,pivot_other j l lj,pivot_other j e ej,
      pivot_other j _ ne,a,b,u]

/-- Each designated pivot has highest coefficient either one or the
specified common phase denominator. -/
theorem pivot_profile (z : ℂ) (M : Matching x y) (e j : Edge x y) (ej : e≠j) :
    ∃ m : ℕ,(expandSite j (pivotEquation z M e j)).natDegree≤m ∧
      ((expandSite j).symm (Polynomial.C ((expandSite j (pivotEquation z M e j)).coeff m))=1 ∨
       (expandSite j).symm (Polynomial.C ((expandSite j (pivotEquation z M e j)).coeff m))=matchingDenom z e) := by
  obtain ⟨d,n,p,ed,en,ep⟩ := constant_denoms z e j ej
  have inverse : (expandSite j).symm (Polynomial.C d)=matchingDenom z e :=
    (expandSite j).symm_apply_eq.mpr ed.symm
  by_cases hp : isCyclePivot M j
  · have eq : expandSite j (pivotEquation z M e j)=
        Polynomial.C d*Polynomial.X^2-Polynomial.C n*Polynomial.X+Polynomial.C p := by
      simp [pivotEquation,hp,matchingCycleRow,show cycleEdge M (spinCycle M j)=j from hp,pivot_self,ed,en,ep]
    refine ⟨2,?_,Or.inr ?_⟩
    · rw [eq,Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      simp [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
        Polynomial.coeff_X,Polynomial.coeff_C,show N≠2 by omega,show N≠0 by omega,show 1≠N by omega]
    · simpa [eq,Polynomial.coeff_C_mul] using inverse
  · have hu : cycleEdge M (spinCycle M j)≠j := hp
    by_cases he : chartBit M j=0 ∨ chartBit M j=1
    · have shape : ∃ a : OtherSites j,expandSite j (pivotEquation z M e j)=Polynomial.X-Polynomial.C a := by
        rcases he with h|h
        · exact ⟨X ⟨e,ej⟩,by simp [pivotEquation,hp,matchingSiteRow,h,pivot_self,pivot_other j e ej]⟩
        · exact ⟨X ⟨cycleEdge M (spinCycle M j),hu⟩,by simp [pivotEquation,hp,matchingSiteRow,h,pivot_self,pivot_other j _ hu]⟩
      obtain ⟨a,ha⟩ := shape
      refine ⟨1,?_,Or.inl ?_⟩
      · rw [ha,Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        simp [Polynomial.coeff_sub,Polynomial.coeff_X,Polynomial.coeff_C,show N≠0 by omega,
          show 1≠N by omega]
      · simp [ha]
    · have shape : expandSite j (pivotEquation z M e j)=
          Polynomial.C d*(Polynomial.X+Polynomial.C (X ⟨cycleEdge M (spinCycle M j),hu⟩))-Polynomial.C n := by
        simp only [pivotEquation,if_neg hp,matchingSiteRow,if_neg (fun h => he (Or.inl h)),if_neg (fun h => he (Or.inr h)),
          map_sub,map_mul,map_add,pivot_self,pivot_other j _ hu,ed,en]
      refine ⟨1,?_,Or.inr ?_⟩
      · rw [shape,Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        simp [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_C,show N≠0 by omega,
          show 1≠N by omega]
      · simpa [shape,Polynomial.coeff_C_mul] using inverse

end Baxter.XYZ.Collision
