/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPrimitiveMatrix

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

abbrev PopulationRows (x : ℕ) [NeZero x] (p : CarryColour → ℕ) :=
  {v : BoundaryRow x // rowMultiplicity v=p}

/-- The population sector of the unweighted physical row transfer. -/
def populationTransfer (x : ℕ) [NeZero x] (p : CarryColour → ℕ) : Matrix (PopulationRows x p) (PopulationRows x p) ℕ :=
  (colourTransfer x).submatrix Subtype.val Subtype.val

theorem populationTransfer_power (x : ℕ) [NeZero x] (p : CarryColour → ℕ) (m : ℕ)
    (v w : PopulationRows x p) : (populationTransfer x p^m) v w=(colourTransfer x^m) v.val w.val := by
  classical
  induction m generalizing v with
  | zero =>
    by_cases h : v=w
    · subst w; simp
    · have ne : v.val≠w.val := fun h' => h (Subtype.ext h')
      simp [h,ne]
  | succ m ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply,
      ←Fintype.sum_subtype_add_sum_subtype (fun u : BoundaryRow x => rowMultiplicity u=p)]
    have off (u : {u : BoundaryRow x // ¬rowMultiplicity u=p}) : colourTransfer x v.val u.val=0 := by
      obtain ⟨c,hc⟩ := Function.ne_iff.mp (show rowMultiplicity v.val≠rowMultiplicity u.val from
        fun h => u.property (h.symm.trans v.property))
      exact transfer_sector_zero _ _ _ hc
    simp only [off,zero_mul,Finset.sum_const_zero,add_zero]
    exact Finset.sum_congr rfl (fun u _ => congrArg (colourTransfer x v.val u.val * ·) (ih u))

theorem full_population_primitive (x : ℕ) [NeZero x] (p : CarryColour → ℕ) (hp : ∀ a,0<p a) :
    ∃ N,0<N ∧ ∀ v w : PopulationRows x p,0<(populationTransfer x p^N) v w := by
  obtain ⟨N,hN,pos⟩ := physical_population_power x
  exact ⟨N,hN,fun v w => by
    rw [populationTransfer_power]
    exact pos v.val w.val (fun a => v.property.symm ▸ hp a) (v.property.trans w.property.symm)⟩

end Baxter.XYZ.Honeycomb

