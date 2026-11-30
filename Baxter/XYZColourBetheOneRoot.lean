/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheOrdering
import Baxter.XYZColourBetheFinite

/-! A finite on-shell Bethe eigenvector in the first nontrivial sector. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

private theorem reverse_exchange (s u v : K) (hu : u≠0) (hv : v≠0)
    (hz : distinctWeight s (u/v)≠0) (hw : distinctWeight s (v/u)≠0) (b : Fin 2) :
    exchange s (v/u) 0 b.succ / distinctWeight s (v/u)=
      -(exchange s (u/v) b.succ 0 / distinctWeight s (u/v)) := by
  rw [←neg_div,div_eq_div_iff hw hz]
  have tw : b=0 ∨ b=1 := by omega
  rcases tw with rfl|rfl <;>
    simp (config := {decide := true}) [distinctWeight,exchange] <;>
    field_simp <;> ring

def oneValue (s u v : K) (n : ℕ) :=
  (equalWeight s (v/u)/distinctWeight s (v/u))*equalWeight s u^n+
    (1+equalWeight s (u/v)/distinctWeight s (u/v))*distinctWeight s u^n

theorem oneRoot_eigen {s u v : K} {n : ℕ} (b : Fin 2) (hu : u≠0) (hv : v≠0)
    (hz : distinctWeight s (u/v)≠0) (hw : distinctWeight s (v/u)≠0)
    (bethe : equalWeight s v^n=distinctWeight s v^n) :
    transferOp s u (create s v b (seed n))=oneValue s u v n • create s v b (seed n) := by
  have reg : regularOrder s u [(v,b)] := ⟨hu,hv,hz,hw,trivial,trivial⟩
  have A := orderA_actual s n u [(v,b)] reg
  have D (i : Fin 2) := orderD_actual s n u i i [(v,b)] reg
  let V := create s v b (seed n)
  let U := create s u b (seed n)
  have desiredA : diagonal s u V=(equalWeight s (v/u)/distinctWeight s (v/u)*equalWeight s u^n) • V-
      (exchange s (v/u) 0 b.succ/distinctWeight s (v/u)*equalWeight s v^n) • U := by
    simp only [creationWord,orderA,one_mul,map_smul,smul_smul,smul_sub] at A
    simpa only [U,V,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using A
  have same : lower s u b b V=(equalWeight s (u/v)/distinctWeight s (u/v)*distinctWeight s u^n) • V-
      (exchange s (u/v) b.succ 0/distinctWeight s (u/v)*distinctWeight s v^n) • U := by
    have H := D b
    simp only [creationWord,orderD,one_mul,ite_true,
      show straight s (u/v) b.succ b.succ=equalWeight s (u/v) from if_pos rfl,
      show exchange s (u/v) b.succ b.succ=0 from if_pos rfl,map_smul,smul_smul,smul_sub,zero_mul,zero_smul,add_zero] at H
    simpa only [U,V,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using H
  have diff (i : Fin 2) (hi : i≠b) : lower s u i i V=distinctWeight s u^n • V := by
    have H := D i
    rw [orderD,orderD,if_pos rfl,one_mul,orderD,if_neg hi,orderD,if_neg hi] at H
    simp only [map_zero,smul_zero,add_zero,sub_zero,map_smul,smul_smul] at H
    rw [show straight s (u/v) i.succ b.succ=distinctWeight s (u/v) from if_neg (Fin.succ_inj.not.mpr hi),
      ←mul_assoc,inv_mul_cancel₀ hz,one_mul] at H
    exact H
  have pair : (∑ i : Fin 2,lower s u i i V)=lower s u b b V+distinctWeight s u^n • V := by
    have hb : b=0 ∨ b=1 := by omega
    rcases hb with rfl|rfl <;> simp [Fin.sum_univ_two,diff,add_comm]
  change (∑ a : Fin 3,entry s u a a) V=_
  simp only [Fin.sum_univ_succ]
  change diagonal s u V+(∑ i : Fin 2,lower s u i i V)=_
  rw [pair,desiredA,same,reverse_exchange s u v hu hv hz hw,bethe]
  unfold oneValue
  module

end Baxter.XYZ.Honeycomb.Bethe
