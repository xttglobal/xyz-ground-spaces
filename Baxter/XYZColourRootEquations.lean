/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootFixed
import Mathlib.Data.Fin.Rev

/-! Ordered real logarithmic Bethe solutions obtained by the finite
fixed-point construction. The reflection identities supply the two
zero first moments that convert the update to the physical equations. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

def indexAngle {m : ℕ} (i : Fin m) := 2*π*(((i:ℕ):ℝ)+1/2-(m:ℝ)/2)

def RealRootEquations {m : ℕ} (r : ℝ) (w : Roots m) : Prop :=
  (∀ i,3*(m:ℝ)*rootPhase r (w.1 i)-
    (∑ j,rootPhase (r^2) (w.1 i-w.1 j))+(∑ j,rootPhase r (w.1 i-w.2 j))=indexAngle i) ∧
  (∀ i,(∑ j,rootPhase r (w.2 i-w.1 j))-
    (∑ j,rootPhase (r^2) (w.2 i-w.2 j))=indexAngle i)

theorem center_rev {m : ℕ} (i : Fin m) : center i.rev= -center i := by
  have h := i.isLt
  have h' : (i.rev:ℕ)+(i:ℕ)+1=m := by change m-(i.val+1)+i.val+1=m; omega
  have e : ((i.rev:ℕ):ℝ)+((i:ℕ):ℝ)+1=m := by exact_mod_cast h'
  unfold center
  rw [show ((i.rev:ℕ):ℝ)=(m:ℝ)-(i:ℕ)-1 by linarith]
  ring

def reflectRoots {m : ℕ} (w : Roots m) : Roots m := (fun i => -w.1 i.rev,fun i => -w.2 i.rev)

private theorem reflected_mean {m : ℕ} (r a : ℝ) (b : Fin m → ℝ) :
    rootMean (fun j => phaseCorrection r (-a-(-b j.rev)))= -rootMean (fun j => phaseCorrection r (a-b j)) := by
  simp_rw [show ∀ j : Fin m,-a-(-b j.rev)= -(a-b j.rev) from fun _ => by ring,phase_odd]
  have eq := Equiv.sum_comp Fin.revPerm (fun j => phaseCorrection r (a-b j))
  simp only [rootMean,Finset.sum_neg_distrib,neg_div]
  exact congrArg (fun t : ℝ => -(t/(m:ℝ))) eq

theorem update_reflects {m : ℕ} (r : ℝ) (w : Roots m) :
    updateRoots r (reflectRoots w)=reflectRoots (updateRoots r w) := by
  apply Prod.ext <;> funext i <;>
    simp only [reflectRoots,updateRoots,phase_odd,reflected_mean,center_rev] <;> ring

theorem crystalBranch_reflects {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (hb : r≤1/17) :
    reflectRoots (crystalBranch hm hr hb)=crystalBranch hm hr hb :=
  (update_contracts hm hr hb).fixedPoint_unique (by
    unfold Function.IsFixedPt
    rw [update_reflects,crystalBranch_fixed])

private theorem sum_odd {m : ℕ} (w : Fin m → ℝ) (h : ∀ i,-w i.rev=w i) : ∑ i,w i=0 := by
  have e := Equiv.sum_comp Fin.revPerm w
  have t : (∑ i : Fin m,-w i.rev)=∑ i,w i := Finset.sum_congr rfl (fun i _ => h i)
  rw [Finset.sum_neg_distrib] at t
  change (∑ i : Fin m,w i.rev)=∑ i,w i at e
  linarith

theorem crystalBranch_equations {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (hb : r≤1/17) :
    RealRootEquations r (crystalBranch hm hr hb) := by
  let w := crystalBranch hm hr hb
  have reflect : reflectRoots w=w := crystalBranch_reflects hm hr hb
  have sum₁ : ∑ i,w.1 i=0 := sum_odd _ (fun i => congrArg (fun t : Roots m => t.1 i) reflect)
  have sum₂ : ∑ i,w.2 i=0 := sum_odd _ (fun i => congrArg (fun t : Roots m => t.2 i) reflect)
  have eq : updateRoots r w=w := crystalBranch_fixed hm hr hb
  have den : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  change RealRootEquations r w
  constructor
  · intro i
    have E := congrArg (fun t : Roots m => t.1 i) eq
    change center i-3/2*phaseCorrection r (w.1 i)+_-_=w.1 i at E
    simp only [center,rootMean,Nat.cast_mul,Nat.cast_ofNat] at E
    field_simp [den] at E
    simp only [rootPhase,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,sum₁,sum₂,indexAngle,
      ←Finset.mul_sum,sub_zero]
    linear_combination -E
  · intro i
    have E := congrArg (fun t : Roots m => t.2 i) eq
    change center i-2*_+_=w.2 i at E
    simp only [center,rootMean,Nat.cast_mul,Nat.cast_ofNat] at E
    field_simp [den] at E
    simp only [rootPhase,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,sum₁,sum₂,indexAngle,
      ←Finset.mul_sum,sub_zero]
    linear_combination -E

end Baxter.XYZ.Honeycomb.Bethe
