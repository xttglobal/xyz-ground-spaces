/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootSpacing

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

theorem inverse_half_sum (n : ℕ) :
    (∑ i : Fin (2*n),1/√|((i.val:ℝ)+1/2)-(n:ℝ)|)≤8*√(n:ℝ) := by
  rw [two_mul]
  have mirror (i : Fin n) : |((i.rev.val:ℝ)+1/2)-(n:ℝ)|=(i.val:ℝ)+1/2 := by
    have d : i.rev.val+i.val+1=n := by change n-(i.val+1)+i.val+1=n; omega
    have e : (i.rev.val:ℝ)+(i.val:ℝ)+1=n := by exact_mod_cast d
    rw [show (i.rev.val:ℝ)+1/2-(n:ℝ)= -((i.val:ℝ)+1/2) by linarith,abs_neg,abs_of_nonneg (by positivity)]
  have item (i : Fin n) : 1/√((i.val:ℝ)+1/2)≤2/√((i.val:ℝ)+1) := by
    have a : 0<√((i.val:ℝ)+1/2) := by positivity
    have b : 0<√((i.val:ℝ)+1) := by positivity
    apply (div_le_div_iff₀ a b).mpr
    nlinarith [sq_sqrt (show 0≤(i.val:ℝ)+1/2 by positivity),sq_sqrt (show 0≤(i.val:ℝ)+1 by positivity),Nat.cast_nonneg (α:=ℝ) i.val]
  have sum : (∑ i : Fin n,1/√((i.val:ℝ)+1/2))≤4*√(n:ℝ) := by
    apply (Finset.sum_le_sum (fun i _ => item i)).trans
    simp_rw [show ∀ x : ℝ,2/x=2*(1/x) from fun _ => by ring]
    rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j : ℕ => 1/√((j:ℝ)+1)) n]
    linarith [inverse_sqrt_sum n]
  rw [Fin.sum_univ_add]
  have F (i : Fin n) : |(((Fin.natAdd n i).val:ℝ)+1/2)-(n:ℝ)|=(i.val:ℝ)+1/2 := by
    change |((n+i.val:ℕ):ℝ)+1/2-(n:ℝ)|=_
    rw [Nat.cast_add,show (n:ℝ)+i.val+1/2-n=(i.val:ℝ)+1/2 by ring,abs_of_nonneg (by positivity)]
  simp_rw [F]
  have l : (∑ i : Fin n,1/√|(((Fin.castAdd n i).val:ℝ)+1/2)-(n:ℝ)|)=∑ i : Fin n,1/√((i.val:ℝ)+1/2) := by
    simp only [Fin.val_castAdd]
    rw [←Equiv.sum_comp Fin.revPerm (fun i : Fin n => 1/√|((i.val:ℝ)+1/2)-n|)]
    simp only [Fin.revPerm_apply,mirror]
  rw [l]
  linarith

theorem chord_average_bound {n : ℕ} (hn : 0<n) {r : ℝ} (hr : 0≤r) (h1 : r<1)
    {w : Roots (2*n)} (symm : reflectRoots w=w) (eqs : RealRootEquations r w)
    (pos : ∀ t,0<derivativeSecond r w t) {M : ℝ} (bound : ∀ t,derivativeSecond r w t≤M) :
    (∑ i,1/√‖1-circleValue (w.2 i)‖)/(6*n)≤8*√(6*M)/6 := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have MP := (pos 0).trans_le (bound 0)
  let a (i : Fin (2*n)) := |((i.val:ℝ)+1/2)-(n:ℝ)|
  have ap (i : Fin (2*n)) : 0<a i := by
    apply abs_pos.mpr
    intro h
    have z : (2:ℝ)*i.val+1=2*n := by linarith
    have e : (2:ℕ)*i.val+1=2*n := by exact_mod_cast z
    omega
  have item (i : Fin (2*n)) : 1/√‖1-circleValue (w.2 i)‖≤√(6*M)*√(n:ℝ)*(1/√(a i)) := by
    have h := second_root_chord (by omega : 0<2*n) hr h1 symm eqs pos bound i
    push_cast at h
    rw [show 2*(n:ℝ)/2=n by ring] at h
    change 4*a i/(3*(2*(n:ℝ)))≤M*‖1-circleValue (w.2 i)‖ at h
    let d := ‖1-circleValue (w.2 i)‖
    have rel : a i≤(6*M)*(n:ℝ)*d := by
      have l := (div_le_iff₀ (by positivity : 0<3*(2*(n:ℝ)))).mp h
      dsimp only [d]; nlinarith [(ap i).le]
    have dp : 0<d := by by_contra! fail; have := mul_nonpos_of_nonneg_of_nonpos (show 0≤(6*M)*(n:ℝ) by positivity) fail; linarith [ap i]
    apply (div_le_iff₀ (sqrt_pos.mpr dp)).mpr
    have key := sqrt_le_sqrt rel
    rw [sqrt_mul (by positivity : 0≤(6*M)*(n:ℝ)),sqrt_mul (by positivity : 0≤6*M)] at key
    have A := sqrt_pos.mpr (ap i)
    calc
      1=√(a i)*(1/√(a i)) := by field_simp [A.ne']
      _≤(√(6*M)*√(n:ℝ)*√d)*(1/√(a i)) := mul_le_mul_of_nonneg_right key (by positivity)
      _=_ := by ring
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => item i)) (by positivity)).trans
  rw [←Finset.mul_sum]
  have E := mul_le_mul_of_nonneg_left (inverse_half_sum n) (show 0≤√(6*M)*√(n:ℝ) by positivity)
  apply (div_le_div_of_nonneg_right E (by positivity)).trans_eq
  rw [mul_assoc,show √(n:ℝ)*(8*√(n:ℝ))=8*(n:ℝ) by nlinarith [sq_sqrt np.le]]
  field_simp [np.ne']

end Baxter.XYZ.Honeycomb.Bethe
