/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTrialVectors
import Baxter.XYZSpaces

noncomputable section
open Matrix
namespace Baxter.XYZ
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem coherent_reindex (u : I → Spinor) (p : Equiv.Perm I) (hu : ∀ i, u (p i)=u i) (s : Word I) :
    productVector u (s ∘ p) = productVector u s := by
  have H := Equiv.prod_comp p (fun i => u i (s i))
  simpa only [productVector,Function.comp_apply,hu] using H

theorem oneDefect_reindex (u b : I → Spinor) (p : Equiv.Perm I) (hu : ∀ i, u (p i)=u i)
    (hb : ∀ i, b (p i)=b i) (s : Word I) (i : I) :
    oneDefect u b i (s ∘ p) = oneDefect u b (p i) s := by
  have H := Equiv.prod_comp p (fun j => Function.update u (p i) (b (p i)) j (s j))
  have he (j : I) : Function.update u (p i) (b (p i)) (p j) = Function.update u i (b i) j := by
    by_cases hj : j=i
    · simp [hj,hb]
    · simp [Function.update_of_ne (p.injective.ne hj),Function.update_of_ne hj,hu]
  simpa only [oneDefect,productVector,Function.comp_apply,he] using H

theorem trial_reindex (u b : I → Spinor) (p : Equiv.Perm I) (hu : ∀ i, u (p i)=u i)
    (hb : ∀ i, b (p i)=b i) (φ : I → ℂ) (a : ℂ) (ha : ∀ i, φ (p i)=a*φ i) (s : Word I) :
    a*trialVector (oneDefect u b) φ (s ∘ p) = trialVector (oneDefect u b) φ s := by
  simp only [trialVector,Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← mul_assoc, ← ha,oneDefect_reindex u b p hu hb]
  exact Equiv.sum_comp p (fun i => φ i * oneDefect u b i s)

theorem character_orthogonal (p : Equiv.Perm I) (g w : Word I → ℂ) (a : ℂ) (ha : a≠1)
    (hg : ∀ s, g (s ∘ p)=g s) (hw : ∀ s, a*w (s ∘ p)=w s) : star g ⬝ᵥ w=0 := by
  let q := Equiv.arrowCongr p.symm (Equiv.refl Bool)
  have hq (s : Word I) : q s = s ∘ p := by rfl
  have H := Equiv.sum_comp q (fun s => star (g s)*w s)
  simp only [hq,hg] at H
  have he := congrArg (a*·) H
  simp only [Finset.mul_sum] at he
  simp_rw [mul_left_comm a _ (w _),hw] at he
  simp_rw [← mul_left_comm a _ (w _)] at he
  rw [← Finset.mul_sum] at he
  change star g ⬝ᵥ w = a*(star g ⬝ᵥ w) at he
  exact (mul_eq_zero.mp (show (a-1)*(star g ⬝ᵥ w)=0 by linear_combination -he)).resolve_left
    (sub_ne_zero.mpr ha)

theorem trial_onsite {B : Type*} [Fintype B] [DecidableEq B] (k : ℕ) (u b : B → Spinor)
    (φ : B → ℂ) : OnsiteSymmetric (k:=k) (trialVector (oneDefect (u ∘ Prod.fst) (b ∘ Prod.fst))
      (φ ∘ Prod.fst)) := by
  intro π s
  let p : Equiv.Perm (B × Fin k) := {
    toFun := fun (t,j) => (t,π t j)
    invFun := fun (t,j) => (t,(π t).symm j)
    left_inv := fun ⟨t,j⟩ => by simp
    right_inv := fun ⟨t,j⟩ => by simp }
  change trialVector _ _ (s ∘ p)=_
  simpa only [one_mul] using trial_reindex (u ∘ Prod.fst) (b ∘ Prod.fst) p (fun _ => rfl) (fun _ => rfl)
    (φ ∘ Prod.fst) 1 (fun _ => by simp [p]) s

end Baxter.XYZ
