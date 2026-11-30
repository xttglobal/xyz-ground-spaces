/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheSpectrum
import Baxter.XYZColourPrimitiveDeformed

/-! Restriction of the finite deformed Yang--Baxter transfer to the real
positive physical population block, with its normalization and signs. -/
noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb.Bethe

private theorem periodic_cast (x : ℕ) [NeZero x] (s : ℝ) (v w : BoundaryRow x) :
    periodic x (normalizedVertex (s:ℂ)) v w=((periodic x (normalizedVertex s) v w:ℝ):ℂ) := by
  simp only [periodic,Matrix.of_apply,Complex.ofReal_sum,Complex.ofReal_prod]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  unfold normalizedVertex
  split_ifs <;> norm_num

def rowFactor (s : ℝ) (x : ℕ) : ℂ := (-((s:ℂ)^2)*(1-(s:ℂ)^6))^x

theorem even_entry (x : ℕ) [NeZero x] (s : ℝ) (v w : BoundaryRow x)
    (he : ∀ a,(rowMultiplicity v a:ZMod 2)=0) :
    periodic x (vertex (s:ℂ) s) v w=
      rowFactor s x*(rowSign v:ℂ)*(rowSign w:ℂ)*(crystalTransfer x s v w:ℂ) := by
  rw [periodic_point]
  change rowFactor s x*periodic x (normalizedVertex (s:ℂ)) v w=_
  rw [periodic_cast,periodic_even x s v w he]
  push_cast
  ring

theorem physical_population_spectrum (x : ℕ) [NeZero x] (s : ℝ) (hs : 0≤s) (h1 : s≤1)
    (p : CarryColour → ℕ) (he : ∀ a,(p a:ZMod 2)=0) (L : ℂ) (wave : Wave ℂ)
    (eigen : transferOp (s:ℂ) s wave=(rowFactor s x*L) • wave) (factor : rowFactor s x≠0)
    (witness : ∃ v : PopulationRows x p,readWave wave v.val≠0) :
    L∈spectrum ℂ ((crystalPopulation x p s).map Complex.ofReal) := by
  classical
  let f (w : BoundaryRow x) := (rowSign w:ℂ)*readWave wave w
  let f' (w : PopulationRows x p) := f w.val
  have ds (w : BoundaryRow x) : (rowSign w:ℂ)*(rowSign w:ℂ)=1 := by exact_mod_cast rowSign_square w
  have sn (w : BoundaryRow x) : (rowSign w:ℂ)≠0 := fun h => by simpa [h] using ds w
  have nz : f'≠0 := by
    obtain ⟨w,hw⟩ := witness
    exact fun h => mul_ne_zero (sn _) hw (congrFun h w)
  let T := (crystalPopulation x p s).map Complex.ofReal
  have eig : T *ᵥ f'=L • f' := by
    funext v
    let sign := (rowSign v.val:ℂ)
    have ev (a) : (rowMultiplicity v.val a:ZMod 2)=0 := by rw [v.property]; exact he a
    have H := congrFun (readWave_transfer x (s:ℂ) s wave) v.val
    rw [eigen] at H
    change (∑ w,periodic x (vertex (s:ℂ) s) v.val w*readWave wave w)=rowFactor s x*L*readWave wave v.val at H
    simp_rw [even_entry x s v.val _ ev] at H
    have term (w : BoundaryRow x) : rowFactor s x*sign*(rowSign w:ℂ)*(crystalTransfer x s v.val w:ℂ)*readWave wave w=
        (rowFactor s x*sign)*((crystalTransfer x s v.val w:ℂ)*f w) := by dsimp [f]; ring
    change (∑ w,rowFactor s x*sign*(rowSign w:ℂ)*(crystalTransfer x s v.val w:ℂ)*readWave wave w)=_ at H
    simp_rw [term] at H
    rw [←Finset.mul_sum,←Fintype.sum_subtype_add_sum_subtype (fun w : BoundaryRow x => rowMultiplicity w=p)] at H
    have off (w : {w : BoundaryRow x // ¬rowMultiplicity w=p}) : crystalTransfer x s v.val w.val=0 := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp w.property
      have hzero := transfer_sector_zero v.val w.val j (fun e => hj ((congrFun v.property j).symm.trans e).symm)
      have hb := crystal_bounds hs h1 x v.val w.val
      rw [hzero] at hb
      exact le_antisymm (by simpa using hb.2) (by simpa using hb.1)
    simp only [off,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,add_zero] at H
    apply mul_left_cancel₀ (mul_ne_zero factor (sn v.val))
    change (rowFactor s x*sign)*(∑ w : PopulationRows x p,(crystalTransfer x s v.val w.val:ℂ)*f w.val)=
      (rowFactor s x*sign)*(L*(sign*readWave wave v.val))
    rw [H]
    linear_combination -(rowFactor s x*L*readWave wave v.val)*(ds v.val)
  rw [←Matrix.spectrum_toLin']
  exact Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr eig,nz⟩))

end Baxter.XYZ.Honeycomb.Bethe
