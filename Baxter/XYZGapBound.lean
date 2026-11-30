/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTriangularGap

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

/-- Variational definition of the first excitation energy above the ground
eigenspace inside the tensor product of physical spin-k/2 spaces. -/
def triangularGap {x y : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y) (k : ℕ) (z : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : Word (Cell x y × Fin k) → ℂ, OnsiteSymmetric v ∧ v≠0 ∧
    (∀ g∈triangularGround hx hy k z, star g ⬝ᵥ v=0) ∧
    r = (star v ⬝ᵥ ((triangularH hx hy k z-triangularEnergy x y k z • 1) *ᵥ v)).re /
          (star v ⬝ᵥ v).re}

theorem triangular_gap_chord {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y)
    (hk : 0<k) (hL : 4≤max x y) (z : ℝ) (hz : 0<z) (hz' : z<1) :
    triangularGap hx hy k z ≤ 3*k*faceBound z*(waveStep (max x y))^2 := by
  obtain ⟨v,hv,hv',hort,hE⟩ := triangular_gap_trial_chord hx hy hk hL z hz hz'
  let E (w : Word (Cell x y × Fin k) → ℂ) :=
    (star w ⬝ᵥ ((triangularH hx hy k z-triangularEnergy x y k z • 1) *ᵥ w)).re
  let N (w : Word (Cell x y × Fin k) → ℂ) := (star w ⬝ᵥ w).re
  have hn : 0<N v := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv')).1
  apply le_trans (b:=E v/N v)
  · apply csInf_le
    · refine ⟨0,?_⟩
      rintro r ⟨w,_,_,_,rfl⟩
      apply div_nonneg
      · exact (Complex.nonneg_iff.mp ((triangular_ground_energy hx hy hk z hz.le).1.dotProduct_mulVec_nonneg w)).1
      · exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg w)).1
    · exact ⟨v,hv,hv',hort,rfl⟩
  · exact (div_le_iff₀ hn).mpr hE

theorem triangular_gap_upper {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y)
    (hk : 0<k) (hL : 4≤max x y) (z : ℝ) (hz : 0<z) (hz' : z<1) :
    triangularGap hx hy k z ≤ (12*k*faceBound z*Real.pi^2)/((max x y:ℕ):ℝ)^2 := by
  apply (triangular_gap_chord hx hy hk hL z hz hz').trans
  calc
    _ ≤ 3*k*faceBound z*(2*Real.pi/(max x y:ℕ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (waveStep_le _) 2)
        (mul_nonneg (by positivity) (faceBound_nonneg z))
    _ = _ := by ring

end Baxter.XYZ
