/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootCoverBranch
import Baxter.XYZColourAnalyticBranch
import Baxter.XYZColourBethePressure
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open Set Filter Real Matrix
open scoped Topology
namespace Baxter.XYZ.Honeycomb.Bethe

/-- Spectral membership of the crystalline branch on a positive interval. -/
def HasSmallCrystalSpectrum (n : ℕ) [NeZero n] : Prop :=
    ∃ ε : ℝ,0<ε ∧ ∀ (s : ℝ) (hs : 0<s) (_h1 : s<1) (hb : s^3≤1/17),s^3<ε →
      let w := crystalBranch (m:=2*n) (Nat.mul_pos (by decide) (NeZero.pos n)) (pow_nonneg hs.le _) hb
      (rootProduct (s^3) w.2:ℂ)∈spectrum ℂ
        ((crystalPopulation (3*(2*n)) (fun _ => 2*n) s).map Complex.ofReal)

/-- Positive finite-strip vector on any regular centered branch. The
eigenvector certificate is needed only near the crystal. -/
theorem physical_strip_of_local_spectrum {n : ℕ} [NeZero n] {S T c : ℝ} (hS : 0<S)
    (hST : S<T) (hT : T<1)
    (W : SymmetricRootBranch (2*n) (T^3) c (pow_nonneg (hS.trans hST).le _))
    (small : HasSmallCrystalSpectrum n) :
    let b : Icc 0 (T^3) := ⟨S^3,(pow_pos hS 3).le,pow_le_pow_left₀ hS.le hST.le 3⟩
    let q := rootProduct (S^3) (W.roots b).2
    0<q ∧ HasPositiveStrip n S q := by
  let m := 2*n
  have hn : 0<n := NeZero.pos _
  have hm : 0<m := by dsimp [m]; omega
  have t0 := hS.trans hST
  have R0 := (pow_pos t0 3).le
  have R1 := pow_lt_one₀ t0.le hT (by decide : 3≠0)
  let cut (t : ℝ) : Icc 0 (T^3) := projIcc 0 (T^3) R0 (t^3)
  have cutC : Continuous cut := continuous_projIcc.comp (continuous_pow 3)
  let q (t : ℝ) := rootProduct (t^3) (W.roots (cut t)).2
  have cube (t : ℝ) (ht : t∈Ioo 0 T) : t^3∈Icc 0 (T^3) :=
    ⟨(pow_pos ht.1 3).le,pow_le_pow_left₀ ht.1.le ht.2.le _⟩
  have openU : IsOpen (Ioo (0:ℝ) T) := isOpen_Ioo
  have val (t : ℝ) (ht : t∈Ioo 0 T) : (cut t).val=t^3 := by simp [cut,projIcc_of_mem _ (cube t ht)]
  have qa : AnalyticOnNhd ℝ q (Ioo 0 T) := by
    intro t ht
    obtain ⟨f,fa,fw,_,agree⟩ := W.analytic_germ hm R1 (cut t)
    rw [val t ht] at fa fw
    have p : AnalyticAt ℝ (fun u : ℝ => u^3) t := analyticAt_id.pow 3
    have g : AnalyticAt ℝ (fun u : ℝ => rootProduct (u^3) (f (u^3)).2) t := by
      refine analytic_rootProduct_at (fun u : ℝ => u^3) (fun u => (f (u^3)).2) p ?_ (pow_nonneg ht.1.le _) (pow_lt_one₀ ht.1.le (ht.2.trans hT) (by decide)) ?_
      · intro i
        have sc : AnalyticAt ℝ (fun z : Roots m => z.2 i) (f (t^3)) := by
          apply ContDiffAt.analyticAt
          fun_prop
        have fp : AnalyticAt ℝ (fun u : ℝ => f (u^3)) t := fa.comp (f:=fun u : ℝ => u^3) p
        exact sc.comp (f:=fun u : ℝ => f (u^3)) fp
      · intro i
        rw [fw]
        exact equations_rootProduct_regular hn (W.reflects _) (W.equations _) _
    apply g.congr
    filter_upwards [openU.eventually_mem ht,cutC.continuousAt.tendsto.eventually agree] with u hu eq
    rw [val u hu] at eq
    exact congrArg (fun a : Roots m => rootProduct (u^3) a.2) eq
  obtain ⟨ε,he,spec⟩ := small
  let b := min T (min ε (1/17))
  have bp : 0<b := lt_min t0 (lt_min he (by norm_num))
  have bt : b≤T := min_le_left _ _
  have be : b≤ε := (min_le_right _ _).trans (min_le_left _ _)
  have bsmall : b≤1/17 := (min_le_right _ _).trans (min_le_right _ _)
  have H (u : ℝ) (hu : u∈Ioo 0 b) :
      (q u:ℂ)∈spectrum ℂ ((crystalPopulation (3*m) (fun _ => m) u).map Complex.ofReal) := by
    have uT : u<T := hu.2.trans_le bt
    have u1 : u<1 := uT.trans hT
    have u3 : u^3≤u := by nlinarith [mul_nonneg hu.1.le (sub_nonneg.mpr (show u^2≤1 from pow_le_one₀ hu.1.le u1.le))]
    have low : u^3≤1/17 := u3.trans (hu.2.le.trans bsmall)
    have cp : cut u=⟨u^3,(pow_pos hu.1 3).le,(cube u ⟨hu.1,uT⟩).2⟩ := Subtype.ext (val u ⟨hu.1,uT⟩)
    change (rootProduct (u^3) (W.roots (cut u)).2:ℂ)∈_
    rw [cp,W.eq_crystalBranch hm R1 _ low]
    exact spec u hu.1 u1 low (u3.trans_lt (hu.2.trans_le be))
  have mid : b/2∈Ioo 0 b := ⟨by linarith,by linarith⟩
  have full := analytic_balanced_spectrum m isPreconnected_Ioo q qa (show b/2∈Ioo 0 T from ⟨mid.1,mid.2.trans_le bt⟩)
    ((isOpen_Ioo.eventually_mem mid).mono H)
  let inc (a : Icc 0 (S^3)) : Icc 0 (T^3) := ⟨a.val,a.property.1,a.property.2.trans (pow_le_pow_left₀ hS.le hST.le _)⟩
  have ci : Continuous inc := continuous_subtype_val.subtype_mk _
  apply rootProduct_positive_strip hS (hST.trans hT) (fun a => W.roots (inc a)) (W.roots.continuous.comp ci) W.crystal
    (fun a => W.reflects _) (fun a => W.equations _)
  intro u hu hle
  have uT := hle.trans_lt hST
  have out := full u ⟨hu,uT⟩
  simpa only [q,cut,projIcc_of_mem _ (cube u ⟨hu,uT⟩),inc] using out

end Baxter.XYZ.Honeycomb.Bethe
