/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechComplement
import Baxter.XYZKagomeExteriorOrientation
import Baxter.XYZCechTwistProfile

/-! The torus spin twists on complementary physical subsets sum to the
canonical degree of the ambient product of projective lines. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y)
variable (index : Fin k ≃ (Cell x y × Bool) × Bool)

theorem complementary_spin_twist (s : Finset (Fin k)) :
    spinTwist e index sᶜ=negativeTwist (spinTwist e index s) := by
  have counts (v : Cell x y × Bool) :
      (vertexOccupation index s v).val+(vertexOccupation index sᶜ v).val=2 := by
    change (∑ p : Bool,if index.symm (v,p)∈s then 1 else 0)+
      (∑ p : Bool,if index.symm (v,p)∈sᶜ then 1 else 0)=2
    rw [Fintype.sum_bool,Fintype.sum_bool]
    by_cases a : index.symm (v,false)∈s <;> by_cases b : index.symm (v,true)∈s <;> simp [a,b]
  funext i
  change spinTwist e index sᶜ i=(-2)-spinTwist e index s i
  rw [twist_subset,twist_subset]
  simp only [edgeLoad,sideOccupation,Nat.cast_add]
  have h₀ := counts ((e i).1,false)
  have h₁ := counts (whiteEnd (e i),true)
  omega

def spinColumnPair (d q : LaurentIndex n) (hq : q=negativeTwist d) :
    (laurentColumn d).space →ₗ[ℂ] (laurentColumn q).space →ₗ[ℂ] ℂ := by
  subst q
  exact (residueReindex d).toLinearMap.dualMap.comp (columnResidue d)

theorem spinColumnPair_stokes (d q : LaurentIndex n) (hq : q=negativeTwist d)
    (v : (laurentColumn d).space) (w : (laurentColumn q).space) :
    spinColumnPair d q hq ((laurentColumn d).D v) w +
      spinColumnPair d q hq ((laurentColumn d).sign v) ((laurentColumn q).D w)=0 := by
  subst q
  have h := columnResidue_stokes d v (residueReindex d w)
  rw [show (dualColumn d).D (residueReindex d w)=residueReindex d ((laurentColumn (negativeTwist d)).D w)
    from (residueChartMap d).chain w] at h
  exact h

theorem spinColumnPair_row (z : ℂ) (v : Cell x y × Bool) (p : Bool) (d d' f f' : LaurentIndex n)
    (hz : d'=addPowers d (rowWidth e v)) (hf : f=negativeTwist d') (hf' : f'=negativeTwist d)
    (hw : f'=addPowers f (rowWidth e v)) (u : (laurentColumn d).space) (t : (laurentColumn f).space) :
    spinColumnPair d' f hf (rowBetween e z v p d d' hz u) t =
      spinColumnPair d f' hf' u (rowBetween e z v p f f' hw t) := by
  subst d' f f'
  have h := physical_row_adjoint e z d v p u (residueReindex _ t)
  rw [physical_transpose_is_row] at h
  exact h

def physicalExteriorTrace (v w : ∀ s : Finset (Fin k),(laurentColumn (spinTwist e index s)).space) : ℂ :=
  ∑ s : Finset (Fin k),wedgeOrientation s *
    spinColumnPair (spinTwist e index s) (spinTwist e index sᶜ) (complementary_spin_twist e index s)
      (((laurentColumn (spinTwist e index s)).sign^sᶜ.card) (v s)) (w sᶜ)

end Baxter.XYZ.Cech
