/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationRecovery
import Baxter.XYZCechChartSymbol
import Baxter.XYZKagomeCechCellRows
import Mathlib.Algebra.MonoidAlgebra.MapDomain

noncomputable section
namespace Baxter.XYZ.Cech
open MvPolynomial WedgeBlock

abbrev TorusAlgebra (n : ℕ) := AddMonoidAlgebra ℂ (LaurentIndex n)

variable {n x y : ℕ} (e : Fin n ≃ Edge x y)

def chartExponent (s : Bool) : (Edge x y →₀ ℕ) →+ LaurentIndex n where
  toFun a i := if s then -(a (e i):ℤ) else (a (e i):ℤ)
  map_zero' := by ext i; cases s <;> simp
  map_add' a b := by ext i; cases s <;> simp [add_comm]

def chartLaurentMap (s : Bool) : ChartRing x y →ₐ[ℂ] TorusAlgebra n where
  __ := AddMonoidAlgebra.mapDomainRingHom ℂ (chartExponent e s)
  commutes' r := by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 r)=AddMonoidAlgebra.single 0 r
    rw [AddMonoidAlgebra.mapDomain_single,map_zero]

theorem chartLaurent_single (s : Bool) (a : Edge x y →₀ ℕ) (r : ℂ) :
    chartLaurentMap e s (AddMonoidAlgebra.single a r)=AddMonoidAlgebra.single (chartExponent e s a) r :=
  AddMonoidAlgebra.mapDomain_single

theorem chartLaurent_X (s : Bool) (j : Edge x y) :
    chartLaurentMap e s (X j) = AddMonoidAlgebra.single (chartExponent e s (Finsupp.single j 1)) 1 :=
  chartLaurent_single e s _ _

def sectionCharacter : TorusAlgebra n := AddMonoidAlgebra.single (fun _ => 1) 1

theorem chartLaurent_X_inverse (j : Edge x y) :
    chartLaurentMap e true (X j)*chartLaurentMap e false (X j)=1 := by
  rw [chartLaurent_X,chartLaurent_X,AddMonoidAlgebra.single_mul_single,one_mul]
  have eq : chartExponent e true (Finsupp.single j 1)+chartExponent e false (Finsupp.single j 1)=0 := by
    funext i
    change -(Finsupp.single j (1:ℕ) (e i):ℤ)+(Finsupp.single j (1:ℕ) (e i):ℤ)=0
    exact neg_add_cancel _
  rw [eq]
  rfl

theorem finite_monomial_product [NeZero x] [NeZero y] :
    (∏ j : Edge x y,chartLaurentMap e false (X j)) = sectionCharacter := by
  simp only [chartLaurent_X,AddMonoidAlgebra.prod_single,Finset.prod_const_one,sectionCharacter]
  congr 1
  funext i
  simp only [Finset.sum_apply,chartExponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Bool.false_eq_true,if_false]
  simp [Finsupp.single_apply]

private theorem sectionCharacter_unit : IsUnit (sectionCharacter (n:=n)) := by
  apply IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (fun _ : Fin n => (-1:ℤ)) (1:ℂ))
  rw [sectionCharacter,AddMonoidAlgebra.single_mul_single,one_mul]
  have h : (fun _ : Fin n => (1:ℤ))+(fun _ => -1)=0 := by funext i; change 1+(-1:ℤ)=0; norm_num
  rw [h]
  rfl

variable [NeZero x] [NeZero y]

private theorem denominator_unit : IsUnit (chartLaurentMap e false (chartDenominator x y)) := by
  rw [chartDenominator,map_prod,finite_monomial_product]
  exact sectionCharacter_unit

def overlapLaurentMap : SpinOverlap x y →ₐ[ℂ] TorusAlgebra n :=
  IsLocalization.Away.liftAlgHom (chartDenominator x y) (denominator_unit e)

private theorem overlap_variable (j : Edge x y) :
    overlapLaurentMap e (overlapX x y j)=chartLaurentMap e false (X j) :=
  IsLocalization.Away.lift_eq (chartDenominator x y) (denominator_unit e) _

theorem torus_finite (f : ChartRing x y) : overlapLaurentMap e (finiteMap x y f)=chartLaurentMap e false f := by
  have h : (overlapLaurentMap e).comp (finiteMap x y) = chartLaurentMap e false := by
    apply MvPolynomial.algHom_ext
    intro i
    change overlapLaurentMap e ((aeval (overlapX x y)) (X i)) = _
    rw [aeval_X,overlap_variable]
  exact DFunLike.congr_fun h f

theorem torus_reciprocal (f : ChartRing x y) :
    overlapLaurentMap e (reciprocalMap x y f)=chartLaurentMap e true f := by
  have h : (overlapLaurentMap e).comp (reciprocalMap x y) = chartLaurentMap e true := by
    apply MvPolynomial.algHom_ext
    intro i
    change overlapLaurentMap e ((aeval (inverseX x y)) (X i)) = _
    rw [aeval_X]
    have u := chartLaurent_X_inverse e i
    apply (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans u)).mul_left_inj.mp
    rw [u,←overlap_variable,←map_mul,inverseX_mul,map_one]
  exact DFunLike.congr_fun h f

def finiteLaurent (f : ChartRing x y) : TorusAlgebra n := chartLaurentMap e false f

def reciprocalLaurent (g : ChartRing x y) : TorusAlgebra n := sectionCharacter*chartLaurentMap e true g

theorem closed_laurent_transition (z : ℂ) (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y)
    (h : (physicalTwoOpen x y z 1).totalD (twoOpenRepresentative x y z f g p)=0) :
    reciprocalLaurent e g-finiteLaurent e f =
      ∑ i,overlapLaurentMap e (p i)*chartLaurentMap e false (rowAt x y z false i) := by
  classical
  let U := (rowList x y).map (rowOnOverlap x y z)
  let m := ∏ j,overlapX x y j
  let L := finiteWithForms x y z
  let F := reciprocalWithForms x y z
  have he := congrArg (fun a : (physicalTwoOpen x y z 1).carrier => exteriorZero U a.2.2) h
  change _ = exteriorZero U 0 at he
  rw [map_zero] at he
  change exteriorZero U (((WedgeBlock.chart U).scalar (m^1)).act (F.val.base.map (zeroForm _ g))-
    L.val.base.map (zeroForm _ f)-(WedgeBlock.chart U).wedge.block.D (oneForm (rowOnOverlap x y z) p (rowList x y)))=0 at he
  rw [pow_one,F.property g,L.property f,zeroForm_scalar,oneForm_differential,←map_sub,←map_sub,
    exteriorZero_zeroForm,sub_eq_zero,rowList,Finset.sum_map_toList] at he
  have result := congrArg (overlapLaurentMap e) he
  rw [map_sub,map_mul,torus_finite,torus_reciprocal,show overlapLaurentMap e m=sectionCharacter from
    (map_prod _ _ _).trans (by simp only [overlap_variable,finite_monomial_product]),map_sum] at result
  simpa only [finiteLaurent,reciprocalLaurent,map_mul,rowOnOverlap,torus_finite] using result

end Baxter.XYZ.Cech
