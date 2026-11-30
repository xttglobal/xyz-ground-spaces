/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourMonodromy
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

private abbrev Aux := Matrix (Fin 3) (Fin 3) ℤ
private abbrev Word (n : ℕ) := Fin n → Fin 3

private def wordMatrix {n : ℕ} (K : Fin 3 → Fin 3 → Aux) (v w : Word n) :=
  (List.ofFn fun i => K (v i) (w i)).prod

private def marked {n : ℕ} (K : Fin 3 → Fin 3 → Aux) (a b : Fin 3) (v w : Word n) :=
  ∑ i,if v i=a then wordMatrix K (Function.update v i b) w else 0

private theorem word_cons {n : ℕ} (K : Fin 3 → Fin 3 → Aux)
    (s t : Fin 3) (v w : Word n) :
    wordMatrix K (Fin.cons s v) (Fin.cons t w)=K s t*wordMatrix K v w := by
  simp [wordMatrix,List.ofFn_succ]

private theorem update_tail {n : ℕ} (s b : Fin 3) (v : Word n) (i : Fin n) :
    Function.update (Fin.cons (α:=fun _ => Fin 3) s v) i.succ b=
      Fin.cons s (Function.update v i b) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
  | succ j => by_cases h : j=i <;> simp [h]

private theorem marked_cons {n : ℕ} (K : Fin 3 → Fin 3 → Aux)
    (a b s t : Fin 3) (v w : Word n) :
    marked K a b (Fin.cons s v) (Fin.cons t w)=
      (if s=a then K b t*wordMatrix K v w else 0)+K s t*marked K a b v w := by
  unfold marked
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.cons_zero,Fin.update_cons_zero,word_cons,Fin.cons_succ,update_tail]
  apply congrArg (fun x : Aux => (if s=a then K b t*wordMatrix K v w else 0)+x)
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem vertex_commutator : ∀ a b s t : Fin 3,
    Matrix.single b a 1*colourVertex s t-colourVertex s t*Matrix.single b a 1=
      (if t=a then colourVertex s b else 0)-(if s=b then colourVertex a t else 0) := by
  decide

private theorem word_commutator {n : ℕ} (a b : Fin 3) (v w : Word n) :
    Matrix.single b a 1*wordMatrix colourVertex v w-wordMatrix colourVertex v w*Matrix.single b a 1=
      marked (fun t s => colourVertex s t) a b w v-marked colourVertex b a v w := by
  let E : Aux := Matrix.single b a 1
  induction n with
  | zero => simp [wordMatrix,marked]
  | succ n ih =>
    obtain ⟨s,v,rfl⟩ := Fin.exists_cons v
    obtain ⟨t,w,rfl⟩ := Fin.exists_cons w
    rw [word_cons,marked_cons,marked_cons]
    have flip : wordMatrix (fun t s => colourVertex s t) w v=wordMatrix colourVertex v w := rfl
    rw [flip]
    change E*(colourVertex s t*wordMatrix colourVertex v w)-_ = _
    calc
      _ = (E*colourVertex s t-colourVertex s t*E)*wordMatrix colourVertex v w+
          colourVertex s t*(E*wordMatrix colourVertex v w-wordMatrix colourVertex v w*E) := by noncomm_ring
      _ = _ := by
        dsimp only [E]
        rw [vertex_commutator,ih]
        split_ifs <;> noncomm_ring

/-- The untwisted periodic auxiliary trace. -/
def untwistedTransfer (n : ℕ) : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℤ :=
  Matrix.of fun v w => (wordMatrix colourVertex v w).trace

/-- Summing a single recolouring on the incoming row or the outgoing row
gives the same matrix element. This uses all auxiliary paths on the cylinder. -/
theorem transfer_recolour_sum (n : ℕ) (a b : Fin 3) (v w : Fin n → Fin 3) :
    (∑ i,if w i=a then untwistedTransfer n v (Function.update w i b) else 0)=
      ∑ i,if v i=b then untwistedTransfer n (Function.update v i a) w else 0 := by
  have h := congrArg Matrix.trace (word_commutator a b v w)
  rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self,Matrix.trace_sub] at h
  have e := sub_eq_zero.mp h.symm
  unfold marked at e
  simp only [Matrix.trace_sum,apply_ite Matrix.trace,Matrix.trace_zero] at e
  exact e

end Baxter.XYZ.Honeycomb
