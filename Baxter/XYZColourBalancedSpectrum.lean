/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBalance
import Baxter.XYZColourWard

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

/-- Integer auxiliary trace acting on complex row wave functions. -/
def complexTransfer (x : ℕ) : Matrix (Fin x → Fin 3) (Fin x → Fin 3) ℂ :=
  Matrix.of fun v w => (untwistedTransfer x v w:ℂ)

theorem transfer_commutes_recolour (x : ℕ) (a b : Fin 3) :
    complexTransfer x*recolour a b=recolour a b*complexTransfer x := by
  ext v w
  rw [mul_recolour_apply,recolour_mul_apply]
  have h := congrArg (Int.cast : ℤ → ℂ) (transfer_recolour_sum x a b v w)
  simpa [complexTransfer,Int.cast_ite] using h

private theorem count_update {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → Fin 3) (i : I) (a d : Fin 3) :
    wordCount (Function.update w i a) d+(if w i=d then 1 else 0)=
    wordCount w d+(if a=d then 1 else 0) := by
  classical
  have E : (∑ j ∈ Finset.univ.erase i,if Function.update w i a j=d then 1 else 0)=
      ∑ j ∈ Finset.univ.erase i,if w j=d then (1:ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  unfold wordCount
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),←Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Function.update_self,E]
  omega

private def moved (p : Fin 3 → ℕ) (a b d : Fin 3) :=
  p d-(if d=a then 1 else 0)+(if d=b then 1 else 0)

private theorem moved_weight {I : Type*} [Fintype I] [DecidableEq I] (a b : Fin 3) (hab : a≠b)
    (p : Fin 3 → ℕ) (v : (I → Fin 3) → ℂ)
    (h : ∀ w,v w≠0 → ∀ d,wordCount w d=p d) (w : I → Fin 3) (hw : (recolour a b *ᵥ v) w≠0) :
    ∀ d,wordCount w d=moved p a b d := by
  classical
  obtain ⟨i,hi,hv⟩ : ∃ i,w i=b ∧ v (Function.update w i a)≠0 := by
    by_contra! H
    apply hw
    rw [recolour_apply]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj
    · exact H j hj
    · rfl
  intro d
  have H := count_update w i a d
  rw [h _ hv d,hi] at H
  unfold moved
  by_cases da : d=a
  · subst d
    simp only [if_true,Ne.symm hab,hab,if_false,add_zero] at H ⊢
    omega
  · by_cases db : d=b
    · subst d
      simp only [if_true,hab,Ne.symm hab,if_false,Nat.sub_zero] at H ⊢
      omega
    · simp only [da,db,Ne.symm da,Ne.symm db,if_false,add_zero,Nat.sub_zero] at H ⊢
      exact H.symm

private def surplus (n : ℕ) (p : Fin 3 → ℕ) := ∑ d,(p d-n)

private theorem move_surplus (n : ℕ) (p : Fin 3 → ℕ) (a b : Fin 3)
    (ha : n<p a) (hb : p b<n) :
    (∑ d,moved p a b d)=∑ d,p d ∧ surplus n (moved p a b)<surplus n p := by
  fin_cases a <;> fin_cases b <;> simp [surplus,moved,Fin.sum_univ_succ] at * <;> omega

/-- Every eigenvalue on a row of width 3n with fixed vertical populations
has an eigenvector with precisely n edges of each colour. The same
untwisted operator acts on each intervening population sector. -/
theorem balanced_sector_eigenvalue (n : ℕ) (value : ℂ) (p : Fin 3 → ℕ)
    (hp : (∑ d,p d)=3*n) (v : (Fin (3*n) → Fin 3) → ℂ) (hv : v≠0)
    (he : complexTransfer (3*n) *ᵥ v=value • v)
    (hw : ∀ w,v w≠0 → ∀ d,wordCount w d=p d) :
    ∃ u : (Fin (3*n) → Fin 3) → ℂ,u≠0 ∧ complexTransfer (3*n) *ᵥ u=value • u ∧
      ∀ w,u w≠0 → ∀ d,wordCount w d=n := by
  classical
  generalize hs : surplus n p=k
  induction k using Nat.strong_induction_on generalizing p v with
  | h k ih =>
    by_cases h : ∀ d,p d=n
    · exact ⟨v,hv,he,fun w H d => (hw w H d).trans (h d)⟩
    · have pop : p 0+p 1+p 2=3*n := by simpa [Fin.sum_univ_succ,add_assoc] using hp
      have large : ∃ d,n<p d := by
        by_contra! hl
        apply h
        intro d
        have h0 := hl 0
        have h1 := hl 1
        have h2 := hl 2
        fin_cases d
        · change p 0=n; omega
        · change p 1=n; omega
        · change p 2=n; omega
      have small : ∃ d,p d<n := by
        by_contra! hl
        apply h
        intro d
        have h0 := hl 0
        have h1 := hl 1
        have h2 := hl 2
        fin_cases d
        · change p 0=n; omega
        · change p 1=n; omega
        · change p 2=n; omega
      obtain ⟨a,ha⟩ := large
      obtain ⟨b,hb⟩ := small
      have hab : a≠b := fun e => by subst b; omega
      have H := move_surplus n p a b ha hb
      let u := recolour a b *ᵥ v
      have hu : u≠0 := recolour_ne_zero a b v hv (p a) (p b) (by omega)
        (fun w H => ⟨hw w H a,hw w H b⟩)
      have eigen : complexTransfer (3*n) *ᵥ u=value • u := by
        dsimp only [u]
        rw [mulVec_mulVec,transfer_commutes_recolour,←mulVec_mulVec,he,mulVec_smul]
      exact ih _ (hs ▸ H.2) (moved p a b) (H.1.trans hp) u hu eigen (moved_weight a b hab p v hw) rfl

end Baxter.XYZ.Honeycomb
