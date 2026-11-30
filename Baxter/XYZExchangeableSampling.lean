/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Sampling positions in a classical exchangeable word. This finite estimate
is the quantitative step in the moment proof of exchangeable-state representation. -/
noncomputable section
open Filter Topology
namespace Baxter.XYZ

/-- Consistent finite word probabilities. Ordered injections express simultaneous
exchangeability and consistency under partial observation. -/
structure ExchangeableLaw (D : Type*) [Fintype D] [DecidableEq D] where
  weight : ∀ n : ℕ, (Fin n → D) → ℝ
  nonneg : ∀ n s, 0 ≤ weight n s
  total : ∀ n, ∑ s, weight n s = 1
  marginal : ∀ {k n : ℕ} (e : Fin k ↪ Fin n) (s : Fin k → D),
    (∑ t, if t ∘ e = s then weight n t else 0) = weight k s

namespace ExchangeableLaw
variable {D : Type*} [Fintype D] [DecidableEq D] (P : ExchangeableLaw D)

def empirical {n : ℕ} (t : Fin n → D) (a : D) : ℝ :=
  (∑ j, if t j=a then (1:ℝ) else 0)/n

def wordMoment {k : ℕ} (p : D → ℝ) (s : Fin k → D) : ℝ := ∏ i, p (s i)

omit [Fintype D] in
private theorem expand_moment {k n : ℕ} (t : Fin n → D) (s : Fin k → D) :
    wordMoment (empirical t) s =
      (∑ f : Fin k → Fin n, if t ∘ f=s then (1:ℝ) else 0)/(n:ℝ)^k := by
  classical
  simp only [wordMoment,empirical,Finset.prod_div_distrib, Finset.prod_const,Finset.card_univ,
    Fintype.card_fin, Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  simp [Fintype.prod_boole,funext_iff]

private def sampled {k n : ℕ} (s : Fin k → D) (f : Fin k → Fin n) : ℝ :=
  ∑ t, if t ∘ f = s then P.weight n t else 0

private theorem sampled_bounds {k n : ℕ} (s : Fin k → D) (f : Fin k → Fin n) :
    0 ≤ P.sampled s f ∧ P.sampled s f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun t _ => ite_nonneg (P.nonneg n t) le_rfl
  · rw [← P.total n]
    exact Finset.sum_le_sum fun t _ => by split_ifs <;> first | exact le_rfl | exact P.nonneg n t

theorem expected_moment {k n : ℕ} (s : Fin k → D) :
    (∑ t, P.weight n t * wordMoment (empirical t) s) =
      (∑ f : Fin k → Fin n, P.sampled s f)/(n:ℝ)^k := by
  simp_rw [expand_moment,mul_div_assoc',Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [sampled,mul_ite]

private theorem good_count (k n : ℕ) :
    (Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f)).card =
      n.descFactorial k := by
  classical
  let e : {f : Fin k → Fin n // Function.Injective f} ≃ (Fin k ↪ Fin n) :=
    ⟨fun f => ⟨f.val,f.property⟩,fun f => ⟨f,f.injective⟩,fun _ => rfl,fun _ => rfl⟩
  simpa [Fintype.card_subtype,Fintype.card_embedding_eq] using Fintype.card_congr e

theorem moment_error {k n : ℕ} (hn : 0<n) (s : Fin k → D) :
    |(∑ t, P.weight n t * wordMoment (empirical t) s) - P.weight k s| ≤
      1-(n.descFactorial k : ℝ)/(n:ℝ)^k := by
  classical
  let G := Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f)
  let B := Finset.univ.filter (fun f : Fin k → Fin n => ¬Function.Injective f)
  have hsplit : G.card + B.card = n^k := by
    simpa [G,B,Fintype.card_fun] using (Finset.card_filter_add_card_filter_not
      (s:=Finset.univ) (fun f : Fin k → Fin n => Function.Injective f))
  have hg : G.card = n.descFactorial k := good_count k n
  have hdiv : (n:ℝ)^k ≠ 0 := by positivity
  have hw := P.sampled_bounds s (id : Fin k → Fin k)
  change 0 ≤ P.sampled s id ∧ P.sampled s id ≤ 1 at hw
  have hw' : P.sampled s id = P.weight k s := P.marginal (Function.Embedding.refl _) s
  rw [hw'] at hw
  rw [P.expected_moment, div_sub' hdiv, abs_div, abs_of_pos (by positivity : 0<(n:ℝ)^k),
    sub_div' hdiv, div_le_div_iff_of_pos_right (by positivity)]
  have ht : (∑ f : Fin k → Fin n, P.sampled s f) - (n:ℝ)^k * P.weight k s =
      ∑ f ∈ B, (P.sampled s f - P.weight k s) := by
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : Fin k → Fin n => Function.Injective f) (fun f => P.sampled s f - P.weight k s)
    have hz : ∑ f ∈ G, (P.sampled s f - P.weight k s) = 0 := by
      apply Finset.sum_eq_zero
      intro f hf
      exact sub_eq_zero.mpr (P.marginal ⟨f,(Finset.mem_filter.mp hf).2⟩ s)
    change _ + ∑ f ∈ B, _ = _ at hs
    rw [hz,zero_add,Finset.sum_sub_distrib] at hs
    simpa [Fintype.card_fun,nsmul_eq_mul,mul_comm] using hs.symm
  rw [ht]
  have hb : (B.card:ℝ)=(n:ℝ)^k-n.descFactorial k := by
    have h' : (G.card:ℝ) + B.card = (n:ℝ)^k := by exact_mod_cast hsplit
    rw [hg] at h'
    linarith
  calc
    _ ≤ ∑ f ∈ B, |P.sampled s f-P.weight k s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f ∈ B, (1:ℝ) := Finset.sum_le_sum fun f _ => by
      have h := P.sampled_bounds s f
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by simp [hb]

end ExchangeableLaw
end Baxter.XYZ
