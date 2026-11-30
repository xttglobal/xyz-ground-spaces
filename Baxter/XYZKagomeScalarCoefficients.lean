/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeScalarChartKernel
import Baxter.XYZKagomeRawCellTransport
import Baxter.XYZKagomeUniformVertex

/-! Torus expressions for the two scalar Koszul homotopies of a
physical covector vanishing on every normalized component. -/
noncomputable section
namespace Baxter.XYZ.Cech
open MvPolynomial

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ PhysicalRowIndex x y)

theorem spinCharacter_add (a b : LaurentIndex n) :
    spinCharacter (a+b)=spinCharacter a*spinCharacter b := by
  simp only [spinCharacter,AddMonoidAlgebra.single_mul_single,one_mul]

def spinRowWidth (i : Fin k) : LaurentIndex n := fun j => rowWidth e (index i).1 j

def homotopyWeight (i : Fin k) : LaurentIndex n := (fun _ => 1)-spinRowWidth e index i

theorem chart_uniform_embedding (b : Bool) (p : ChartRing x y) :
    cellEmbedding (uniformCell b) (cellCoordinates e (uniformCell b) p)=chartLaurentMap e b p := by
  rw [←vertexPolynomial_embedding e b,vertexPolynomial_coordinates]

theorem uniformCell_weight (d : LaurentIndex n) (b : Bool) :
    cellWeight d (uniformCell b)=if b then d else 0 := by
  funext j; cases b <;> simp [uniformCell,cellWeight]

theorem reciprocal_scalar_row (z : ℂ) (i : Fin k) :
    spinCharacter (spinRowWidth e index i)*chartLaurentMap e true (rowAt x y z true (index i))=
      rawRows e index z i := by
  have h := restore_row e index z (uniformCell true) i 0 (spinRowWidth e index i)
    (by funext j; simp [spinRowWidth,addPowers])
  have hc : cellChoice (uniformCell true) ∘ e.symm=fun _ => true := by
    funext j; simp [uniformCell,cellChoice]
  simpa only [uniformCell_weight,if_true,cellRows,hc,chart_uniform_embedding,
    show spinCharacter (0:LaurentIndex n)=1 from rfl,mul_one,rowAt] using h

variable [NeZero x] [NeZero y]

def finiteScalar (l : Covector x y) : TorusAlgebra n :=
  chartLaurentMap e false (chartAugmentation (fun _ => false) (spinSymbol l))

theorem reciprocal_scalar_symbol (l : Covector x y) :
    finiteScalar e l=spinCharacter (fun _ => 1)*
      chartLaurentMap e true (chartAugmentation (fun _ => true) (spinSymbol l)) := by
  have site (j : Edge x y) (b : Bool) :
      chartLaurentMap e false (chartSite (fun _ => false) j b)=
      chartLaurentMap e false (X j)*chartLaurentMap e true (chartSite (fun _ => true) j b) := by
    cases b
    · simpa only [chartSite,if_true,Bool.true_eq_false,if_false,map_one] using
        ((mul_comm _ _).trans (chartLaurent_X_inverse e j)).symm
    · simp [chartSite]
  have word (w : Word (Edge x y)) :
      (∏ j,chartLaurentMap e false (chartSite (fun _ => false) j (w j)))=
        spinCharacter (fun _ => 1)*∏ j,chartLaurentMap e true (chartSite (fun _ => true) j (w j)) := by
    simp_rw [site]
    rw [Finset.prod_mul_distrib,finite_monomial_product]
    rfl
  simp only [finiteScalar,spinSymbol,chartAugmentation,map_sum,map_mul,map_prod,aeval_C,aeval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [word,(chartLaurentMap e false).commutes,(chartLaurentMap e true).commutes]
  ring

def finiteHomCoefficient (p : PhysicalRowIndex x y → ChartRing x y) (i : Fin k) : TorusAlgebra n :=
  chartLaurentMap e false (p (index i))

def reciprocalHomCoefficient (q : PhysicalRowIndex x y → ChartRing x y) (i : Fin k) : TorusAlgebra n :=
  spinCharacter (homotopyWeight e index i)*chartLaurentMap e true (q (index i))

theorem scalar_homotopy_coefficients [Fact (1<x)] [Fact (1<y)] (z : ℝ) (hz : 0<z) (h1 : z<1)
    (l : Covector x y) (hl : Collision.normalizedRestriction x y z l=0) :
    ∃ p q : PhysicalRowIndex x y → ChartRing x y,
      (∑ i,finiteHomCoefficient e index p i*rawRows e index z i)=finiteScalar e l ∧
      (∑ i,reciprocalHomCoefficient e index q i*rawRows e index z i)=finiteScalar e l := by
  obtain ⟨p,hp⟩ := scalar_chart_rows z hz h1 false l hl
  obtain ⟨q,hq⟩ := scalar_chart_rows z hz h1 true l hl
  have row (i : Fin k) : reciprocalHomCoefficient e index q i*rawRows e index z i=
      spinCharacter (fun _ => 1)*chartLaurentMap e true (q (index i)*rowAt x y z true (index i)) := by
    rw [reciprocalHomCoefficient,←reciprocal_scalar_row,map_mul]
    have weight : homotopyWeight e index i+spinRowWidth e index i=(fun _ => 1) := sub_add_cancel _ _
    rw [←weight,spinCharacter_add]
    ring
  refine ⟨p,q,?_,?_⟩
  · simp only [finiteHomCoefficient,rawRows,finiteScalar,←map_mul,←map_sum]
    rw [index.sum_comp (fun i => p i*rowAt x y z false i),hp]
  · simp only [row,←Finset.mul_sum,←map_sum]
    rw [index.sum_comp (fun i => q i*rowAt x y z true i),hq,reciprocal_scalar_symbol]

end Baxter.XYZ.Cech
