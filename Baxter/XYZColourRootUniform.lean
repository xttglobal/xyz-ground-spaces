/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootPositivity
import Mathlib.Topology.Order.Compact

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Set Filter
open scoped Topology

def density (second : Bool) (r t : ℝ) := cosineDensity (fun j => if second then secondMode (r^j) else firstMode (r^j)) t

theorem density_continuous {A : Type*} [TopologicalSpace A] {R : ℝ} (hR : 0≤R) (h1 : R<1)
    (b : Bool) (s t : A → ℝ) (hs : Continuous s) (ht : Continuous t) (bds : ∀ x,0≤s x ∧ s x≤R) :
    Continuous (fun x => density b (s x) (t x)) := by
  let C (a : ℝ) := if b then secondMode a else firstMode a
  have hc : Continuous C := by
    cases b <;> simp only [C,if_true,if_false,Bool.false_eq_true,firstMode,secondMode]
    all_goals apply Continuous.div <;> first | fun_prop [modeDen] | exact fun x => (modeDen_pos x).ne'
  have cb (a : ℝ) (ha : 0≤a) (h : a≤1) : |C a|≤a := by
    obtain ⟨f,fa,g,ga⟩ := mode_bounds ha
    cases b <;> simp only [C,if_true,if_false,Bool.false_eq_true,abs_of_nonneg f,abs_of_nonneg g]
    · exact fa
    · exact ga.trans (pow_le_of_le_one ha h (by norm_num : 2≠0))
  have series : Continuous (fun x => ∑' j : ℕ,C (s x^(j+1))*cos (2*((j:ℝ)+1)*t x)) := by
    apply continuous_tsum (u:=fun j : ℕ => R^j*R)
    · intro j
      exact (hc.comp (hs.pow _)).mul (Real.continuous_cos.comp (continuous_const.mul ht))
    · exact (summable_geometric_of_lt_one hR h1).mul_right R
    · intro j x
      rw [Real.norm_eq_abs,abs_mul,←pow_succ]
      apply (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans
      rw [mul_one]
      exact (cb _ (pow_nonneg (bds x).1 _) (pow_le_one₀ (bds x).1 ((bds x).2.trans h1.le))).trans
        (pow_le_pow_left₀ (bds x).1 (bds x).2 _)
  exact (hc.comp (hs.pow 0)).add (continuous_const.mul series)

theorem density_uniform_lower {R : ℝ} (hR : 0≤R) (h1 : R<1) :
    ∃ c : ℝ,0<c ∧ ∀ r∈Icc 0 R,∀ t∈Icc (-(π/2)) (π/2),∀ b,density b r t≥c := by
  let T := (Icc (0:ℝ) R) × (Icc (-(π/2)) (π/2))
  have point : Nonempty T := ⟨(⟨0,le_rfl,hR⟩,⟨0,by constructor <;> linarith [pi_pos]⟩)⟩
  let V (p : T) := min (density false p.1.val p.2.val) (density true p.1.val p.2.val)
  have cv (b) : Continuous (fun p : T => density b p.1.val p.2.val) :=
    density_continuous hR h1 b _ _ (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) (fun p => p.1.property)
  have hC : Continuous V := (cv false).min (cv true)
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn ⟨Classical.choice point,Set.mem_univ _⟩ hC.continuousOn
  have hpos := densities_positive p.1.property.1 (p.1.property.2.trans_lt h1) p.2.val
  refine ⟨V p,lt_min (by simpa [density] using hpos.1) (by simpa [density] using hpos.2),?_⟩
  intro r hr t ht b
  let q : T := (⟨r,hr⟩,⟨t,ht⟩)
  have h : V p≤V q := hp (Set.mem_univ q)
  cases b
  · exact h.trans (min_le_left _ _)
  · exact h.trans (min_le_right _ _)

end Baxter.XYZ.Honeycomb.Bethe
