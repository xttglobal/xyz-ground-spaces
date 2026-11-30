/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourCrystalCylinder

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

/-- The finite balanced spectral radius at the physical point is at most
the positive deformed eigenvalue times the explicit one-row weight loss. -/
theorem balancedRadius_le_deformed (k : ℕ) [NeZero (3*k)] {s : ℝ} (hs : 0<s) (h1 : s≤1)
    (q : ℝ) (qp : 0<q) (v : BalancedCut k → ℝ) (vp : ∀ i,0<v i)
    (ev : crystalPopulation (3*k) (fun _ => k) s *ᵥ v=q • v) :
    (balancedRadius k:ℝ)≤q/s^(2*(3*k)) := by
  let E := balancedCutEquiv k
  let c := s^(2*(3*k))
  have cp : 0<c := pow_pos hs _
  let A := balancedCrystal k 1
  let u := v ∘ E
  have hk (i j : BalancedWord k) : 0≤A i j := by
    change 0≤crystalTransfer _ 1 _ _
    rw [crystal_one]; positivity
  have weight (i j : BalancedWord k) : c*A i j≤crystalPopulation (3*k) (fun _ => k) s (E i) (E j) := by
    change c*crystalTransfer (3*k) 1 _ _≤crystalTransfer (3*k) s _ _
    rw [crystal_one]
    exact (crystal_bounds hs.le h1 _ _ _).1
  have sup (i : BalancedWord k) : (A *ᵥ u) i≤q/c*u i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ cp]
    have ee := congrFun ev (E i)
    change (∑ t,crystalPopulation (3*k) (fun _ => k) s (E i) t*v t)=q*v (E i) at ee
    calc
      _ = ∑ j,(c*A i j)*u j := by
        change (∑ j,A i j*u j)*c=_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ j,crystalPopulation (3*k) (fun _ => k) s (E i) (E j)*v (E j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (weight i j) (vp _).le
      _ = _ := (Equiv.sum_comp E (fun j => crystalPopulation (3*k) (fun _ => k) s (E i) j*v j)).trans ee
  let R : NNReal := ⟨q/c,(div_pos qp cp).le⟩
  change (balancedRadius k:ℝ)≤(R:ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro value hv
  have root := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hv)
  have mem := Matrix.mem_spectrum_of_isRoot_charpoly (B:=balancedCritical k) root
  rw [←Matrix.spectrum_toLin'] at mem
  obtain ⟨f,hf⟩ := (Module.End.HasEigenvalue.of_mem_spectrum mem).exists_hasEigenvector
  have h := Perron.eigen_bound A hk (fun i => vp (E i)) sup value f hf.2 hf.apply_eq_smul
  exact_mod_cast h

/-- A common positive eigenvalue of the deformed balanced strip
gives an upper bound for the unweighted periodic count at both finite sizes. -/
theorem physical_count_deformed_bound (x y : ℕ) [NeZero x] [NeZero y] {s : ℝ} (hs : 0<s) (h1 : s≤1)
    (q : ℝ) (qp : 0<q) (v : BalancedCut (2*x) → ℝ) (vp : ∀ i,0<v i)
    (ev : crystalPopulation (3*(2*x)) (fun _ => 2*x) s *ᵥ v=q • v) :
    (Nat.card (Colouring x y):ℝ)^6≤
      (3^y*(x+1:ℝ)^3)^6*(3^(6*x)*(q/s^(2*(3*(2*x))))^y) := by
  apply (physical_count_balanced_radius x y).trans
  gcongr
  exact balancedRadius_le_deformed (2*x) hs h1 q qp v vp ev

end Baxter.XYZ.Honeycomb

