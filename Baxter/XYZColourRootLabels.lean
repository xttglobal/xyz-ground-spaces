/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootCountingFunctions
import Baxter.XYZColourRootOrder

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

private theorem phase_sum_period {d : ℕ} (r t : ℝ) (q : Fin d → ℝ) :
    (∑ i,rootPhase r (t+π-q i))=(∑ i,rootPhase r (t-q i))+(d:ℝ)*(2*π) := by
  simp_rw [show ∀ i,t+π-q i=t-q i+π from fun _ => by ring,phase_period]
  simp [Finset.sum_add_distrib]

theorem counts_period {m : ℕ} (hm : 0<m) (r : ℝ) (w : Roots m) (t : ℝ) :
    countFirst r w (t+π)=countFirst r w t+2*π/3 ∧ countSecond r w (t+π)=countSecond r w t+π/3 := by
  have nz : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  simp only [countFirst,countSecond,phase_period,phase_sum_period,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> field_simp <;> ring

theorem counts_endpoints {m : ℕ} (hm : 0<m) (r : ℝ) {w : Roots m} (hw : reflectRoots w=w) :
    countFirst r w (-(π/2))= -(π/3) ∧ countFirst r w (π/2)=π/3 ∧
      countSecond r w (-(π/2))= -(π/6) ∧ countSecond r w (π/2)=π/6 := by
  have ⟨p,q⟩ := counts_period hm r w (-(π/2))
  rw [show -(π/2)+π=π/2 from by ring] at p q
  have ⟨f,g⟩ := counts_odd hw r (π/2)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem counts_labels {m : ℕ} (hm : 0<m) {r : ℝ} {w : Roots m} (hw : reflectRoots w=w)
    (eqs : RealRootEquations r w) :
    (∀ i,countFirst r w (w.1 i)=countFirst r w (-(π/2))+((i.val:ℝ)+1/2)*(π/(3*m))) ∧
    (∀ i,countSecond r w (w.2 i)=countSecond r w (-(π/2))+((i.val:ℝ)+1/2)*(π/(3*m))) := by
  have nz : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  obtain ⟨a,_,b,_⟩ := counts_endpoints hm r hw
  constructor
  · intro i; rw [a,countFirst,eqs.1,indexAngle,Nat.cast_mul,Nat.cast_ofNat]; field_simp; ring
  · intro i; rw [b,countSecond,eqs.2,indexAngle]; field_simp; ring

end Baxter.XYZ.Honeycomb.Bethe
