/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootLabels
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.MeanValue

/-! Reflection, compact coordinate bounds, and the interior of the counting-derivative tube. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Set Filter
open scoped Topology

theorem continuous_reflectRoots {m : ℕ} : Continuous (@reflectRoots m) := by
  unfold reflectRoots
  fun_prop

private theorem reflected_phase_sum {d : ℕ} (s x : ℝ) (q : Fin d → ℝ) :
    (∑ j : Fin d, rootPhase s (-x - -q j.rev)) = -(∑ j, rootPhase s (x-q j)) := by
  have odd (t : ℝ) : rootPhase s (-t) = -rootPhase s t := by
    simp only [rootPhase, phase_odd]; ring
  simp_rw [show ∀ j : Fin d, -x - -q j.rev = -(x-q j.rev) by intro; ring, odd]
  rw [Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Equiv.sum_comp Fin.revPerm (fun j => rootPhase s (x-q j)))

theorem reflected_root_equations {m : ℕ} {r : ℝ} {w : Roots m}
    (eqs : RealRootEquations r w) : RealRootEquations r (reflectRoots w) := by
  have rev {d : ℕ} (i : Fin d) : indexAngle i.rev = -indexAngle i := by
    have bound := i.isLt
    have n : i.rev.val + i.val + 1 = d := by change d-(i.val+1)+i.val+1=d; omega
    have h : (i.rev.val : ℝ) + i.val + 1 = d := by exact_mod_cast n
    unfold indexAngle
    rw [show (i.rev.val : ℝ) = d-i.val-1 by linarith]
    ring
  have odd (x : ℝ) : rootPhase r (-x) = -rootPhase r x := by
    simp only [rootPhase, phase_odd]; ring
  constructor <;> intro i <;> simp only [reflectRoots, reflected_phase_sum, odd]
  · linear_combination -(eqs.1 i.rev) - rev i
  · linear_combination -(eqs.2 i.rev) - rev i

/-- Midpoint labels lie strictly between the endpoint counts at each level. -/
theorem labelled_roots_in_box {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (h1 : r<1)
    {w : Roots m} (symm : reflectRoots w=w) (eqs : RealRootEquations r w)
    (pos : ∀ x, 0<derivativeFirst r w x ∧ 0<derivativeSecond r w x) :
    (∀ i, w.1 i ∈ Ioo (-(π/2)) (π/2)) ∧ (∀ i, w.2 i ∈ Ioo (-(π/2)) (π/2)) := by
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  let δ := π / (3*m)
  have dp : 0<δ := by dsimp [δ]; positivity
  have go {d : ℕ} (F : ℝ → ℝ) (q : Fin d → ℝ) (mon : StrictMono F)
      (vol : F (π/2) = F (-(π/2)) + (d:ℝ)*δ)
      (lab : ∀ i, F (q i) = F (-(π/2)) + ((i.val:ℝ)+1/2)*δ) (i : Fin d) :
      q i ∈ Ioo (-(π/2)) (π/2) := by
    have idx : (i.val:ℝ)+1 ≤ d := by exact_mod_cast i.isLt
    constructor <;> apply mon.lt_iff_lt.mp
    · rw [lab]; linarith [mul_pos (show 0<(i.val:ℝ)+1/2 by positivity) dp]
    · rw [lab,vol]; linarith only [mul_lt_mul_of_pos_right (show (i.val:ℝ)+1/2 < d by linarith) dp]
  obtain ⟨l₁,u₁,l₂,u₂⟩ := counts_endpoints hm r symm
  have labs := counts_labels hm symm eqs
  constructor
  · apply go _ _ (strictMono_of_deriv_pos (fun t => (count_derivatives hm hr h1 w t).1.deriv.symm ▸ (pos t).1)) _ labs.1
    rw [l₁,u₁]; dsimp [δ]; push_cast; field_simp [mp.ne']; ring
  · apply go _ _ (strictMono_of_deriv_pos (fun t => (count_derivatives hm hr h1 w t).2.deriv.symm ▸ (pos t).2)) _ labs.2
    rw [l₂,u₂]; dsimp [δ]; field_simp [mp.ne']; ring

private theorem continuous_kernel_in_strip {A : Type*} [TopologicalSpace A] {R : ℝ} (h1 : R<1)
    (s t : A → ℝ) (hs : Continuous s) (ht : Continuous t) (hR : 0≤R)
    (bounds : ∀ a, 0≤s a ∧ s a≤R) : Continuous (fun a => phaseKernel (s a) (t a)) := by
  unfold phaseKernel
  apply continuous_const.add
  apply continuous_const.mul
  apply continuous_tsum (u := fun j : ℕ => R^j*R)
  · intro j; fun_prop
  · exact (summable_geometric_of_lt_one hR h1).mul_right R
  · intro j a
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (bounds a).1 _),←pow_succ]
    calc
      _ ≤ (s a)^(j+1)*1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (pow_nonneg (bounds a).1 _)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (bounds a).1 (bounds a).2 _

abbrev RootStrip (m : ℕ) (R : ℝ) := Icc (0:ℝ) R × Roots m

theorem continuous_strip_derivatives {m : ℕ} {R : ℝ} (hR : 0≤R) (h1 : R<1) :
    Continuous (fun p : RootStrip m R × ℝ => derivativeFirst p.1.1.val p.1.2 p.2) ∧
    Continuous (fun p : RootStrip m R × ℝ => derivativeSecond p.1.1.val p.1.2 p.2) := by
  let A := RootStrip m R × ℝ
  let s (p : A) := p.1.1.val
  have hs : Continuous s := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hb (p : A) : 0≤s p ∧ s p≤R := p.1.1.property
  have K (t : A → ℝ) (ht : Continuous t) := continuous_kernel_in_strip h1 s t hs ht hR hb
  have squareBound (p : A) : 0≤s p^2 ∧ s p^2≤R := by
    refine ⟨sq_nonneg _,le_trans ?_ (hb p).2⟩
    nlinarith [mul_nonneg (hb p).1 (sub_nonneg.mpr ((hb p).2.trans h1.le))]
  have Q (t : A → ℝ) (ht : Continuous t) := continuous_kernel_in_strip h1 (fun p => s p^2) t
    (hs.pow 2) ht hR squareBound
  have X (i : Fin (2*m)) : Continuous (fun p : A => p.2-p.1.2.1 i) := by fun_prop
  have Y (i : Fin m) : Continuous (fun p : A => p.2-p.1.2.2 i) := by fun_prop
  constructor
  · exact ((K _ continuous_snd).sub
      ((continuous_finsetSum Finset.univ (fun i _ => Q _ (X i))).div_const _)).add
        ((continuous_finsetSum Finset.univ (fun i _ => K _ (Y i))).div_const _)
  · exact ((continuous_finsetSum Finset.univ (fun i _ => K _ (X i))).div_const _).sub
      ((continuous_finsetSum Finset.univ (fun i _ => Q _ (Y i))).div_const _)

private theorem kernel_period (s t : ℝ) : phaseKernel s (t+π)=phaseKernel s t := by
  unfold phaseKernel
  apply congrArg (fun u : ℝ => 1+2*u)
  apply tsum_congr
  intro j
  rw [show 2*((j:ℝ)+1)*(t+π)=2*((j:ℝ)+1)*t+((j+1:ℕ):ℝ)*(2*π) by push_cast; ring,
    cos_add_nat_mul_two_pi]

private theorem derivatives_periodic {m : ℕ} (r : ℝ) (w : Roots m) :
    Function.Periodic (fun t => (derivativeFirst r w t,derivativeSecond r w t)) π := by
  intro t
  change (derivativeFirst r w (t+π),derivativeSecond r w (t+π)) = _
  simp only [derivativeFirst,derivativeSecond,add_sub_right_comm t π,kernel_period]

/-- Strict positivity above a fixed threshold persists under simultaneous variation of all roots
and of the deformation. Compactness is applied in one period of the counting derivatives. -/
theorem eventually_strip_derivatives {m : ℕ} {R c : ℝ} (hR : 0≤R) (h1 : R<1)
    (p : RootStrip m R) (H : ∀ t,c<derivativeFirst p.1.val p.2 t ∧ c<derivativeSecond p.1.val p.2 t) :
    ∀ᶠ q in 𝓝 p, ∀ t,c≤derivativeFirst q.1.val q.2 t ∧ c≤derivativeSecond q.1.val q.2 t := by
  have ⟨A,B⟩ := continuous_strip_derivatives (m:=m) hR h1
  have e : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0:ℝ) π,
      c<derivativeFirst q.1.val q.2 t ∧ c<derivativeSecond q.1.val q.2 t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact ((A.continuousAt (x:=(p,t))).tendsto.eventually_const_lt (H t).1).and
      ((B.continuousAt (x:=(p,t))).tendsto.eventually_const_lt (H t).2)
  filter_upwards [e] with q h t
  obtain ⟨x,hx,eq⟩ := (derivatives_periodic q.1.val q.2).exists_mem_Ico₀ pi_pos t
  obtain ⟨a,b⟩ := h x ⟨hx.1,hx.2.le⟩
  exact ⟨a.le.trans_eq (congrArg Prod.fst eq).symm,b.le.trans_eq (congrArg Prod.snd eq).symm⟩

end Baxter.XYZ.Honeycomb.Bethe
