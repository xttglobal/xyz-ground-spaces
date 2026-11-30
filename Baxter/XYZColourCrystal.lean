/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourSectors
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

private abbrev allowed (b v d w : Fin 3) :=
  b≠v ∧ ((v=w ∧ d=b) ∨ (w=b ∧ d=v))

/-- A nonnegative anisotropic vertex with the physical honeycomb row cuts.
The cyclic exchange with incoming vertical colour b+1 has unit weight. -/
def crystalVertex (s : ℝ) (b v d w : Fin 3) : ℝ :=
  if allowed b v d w then (if v=w then s else if v=b+1 then 1 else s^2) else 0

/-- Periodic auxiliary contraction with the specified incoming and outgoing
vertical words. At s=1 it counts the unweighted physical fillings. -/
def crystalTransfer (x : ℕ) [NeZero x] (s : ℝ) : Matrix (BoundaryRow x) (BoundaryRow x) ℝ :=
  Matrix.of fun v w => ∑ b : BoundaryRow x,∏ i,crystalVertex s (b i) (v i) (b (i+1)) (w i)

theorem crystal_one (x : ℕ) [NeZero x] (v w : BoundaryRow x) :
    crystalTransfer x 1 v w=(colourTransfer x v w:ℝ) := by
  classical
  let P (b : BoundaryRow x) := ∀ i,allowed (b i) (v i) (b (i+1)) (w i)
  change (∑ b : BoundaryRow x,∏ i,crystalVertex 1 (b i) (v i) (b (i+1)) (w i))=
    (Nat.card (RowFilling v w):ℝ)
  simp only [crystalVertex,one_pow,ite_self,Fintype.prod_boole]
  rw [Nat.card_congr (fillingLoopEquiv v w)]
  change (∑ b : BoundaryRow x,if P b then (1:ℝ) else 0)=(Nat.card {b // P b}:ℝ)
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [←Finset.sum_filter]
  simp

private theorem vertex_bounds {s : ℝ} (hs : 0≤s) (h1 : s≤1) (b v d w : Fin 3) :
    s^2*crystalVertex 1 b v d w≤crystalVertex s b v d w ∧
    crystalVertex s b v d w≤crystalVertex 1 b v d w := by
  have hsq := mul_le_mul_of_nonneg_left h1 hs
  unfold crystalVertex
  split_ifs <;> simp_all [sq] <;> linarith

private theorem vertex_nonneg {s : ℝ} (hs : 0≤s) (b v d w : Fin 3) :
    0≤crystalVertex s b v d w := by unfold crystalVertex; split_ifs <;> positivity

theorem crystal_bounds {s : ℝ} (hs : 0≤s) (h1 : s≤1) (x : ℕ) [NeZero x] (v w : BoundaryRow x) :
    s^(2*x)*(colourTransfer x v w:ℝ)≤crystalTransfer x s v w ∧
    crystalTransfer x s v w≤(colourTransfer x v w:ℝ) := by
  classical
  rw [←crystal_one]
  let V (t : ℝ) (b : BoundaryRow x) (i : ZMod x) := crystalVertex t (b i) (v i) (b (i+1)) (w i)
  change s^(2*x)*(∑ b,∏ i,V 1 b i) ≤ ∑ b,∏ i,V s b i ∧
    (∑ b,∏ i,V s b i) ≤ ∑ b,∏ i,V 1 b i
  rw [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro b _
    have e : s^(2*x)=∏ _ : ZMod x,s^2 := by simp [ZMod.card,pow_mul]
    rw [e,←Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => mul_nonneg (sq_nonneg _) (vertex_nonneg zero_le_one ..))
      (fun i _ => (vertex_bounds hs h1 ..).1)
  · exact Finset.sum_le_sum fun b _ => Finset.prod_le_prod (fun i _ => vertex_nonneg hs ..)
      fun i _ => (vertex_bounds hs h1 ..).2

theorem continuous_crystalTransfer (x : ℕ) [NeZero x] (v w : BoundaryRow x) :
    Continuous (fun s => crystalTransfer x s v w) := by
  unfold crystalTransfer
  change Continuous (fun s : ℝ => ∑ b : BoundaryRow x,∏ i,crystalVertex s (b i) (v i) (b (i+1)) (w i))
  apply continuous_finsetSum
  intro b _
  apply continuous_finsetProd
  intro i _
  unfold crystalVertex
  split_ifs <;> fun_prop

/-- At infinite anisotropy the only surviving transitions are between the
three cyclically ordered crystalline words, with the outgoing phase fixed. -/
theorem crystal_zero (x : ℕ) [NeZero x] (v w : BoundaryRow x) :
    crystalTransfer x 0 v w=if (∀ i,v (i+1)=v i+1) ∧ (∀ i,v i=w i+1) then 1 else 0 := by
  classical
  have local0 (b v d w : Fin 3) : crystalVertex 0 b v d w=
      if w=b ∧ d=v ∧ v=b+1 then (1:ℝ) else 0 := by
    have H : ∀ b v d w : Fin 3, (allowed b v d w ∧ v≠w ∧ v=b+1) ↔
      w=b ∧ d=v ∧ v=b+1 := by decide
    unfold crystalVertex
    have hh := H b v d w
    split_ifs <;> norm_num <;> tauto
  let Q := (∀ i,v (i+1)=v i+1) ∧ (∀ i,v i=w i+1)
  change (∑ b : BoundaryRow x,∏ i,crystalVertex 0 (b i) (v i) (b (i+1)) (w i))=if Q then 1 else 0
  simp only [local0,Fintype.prod_boole]
  have eqv (b : BoundaryRow x) : (∀ i,w i=b i ∧ b (i+1)=v i ∧ v i=b i+1) ↔ b=w ∧ Q := by
    constructor
    · intro h
      obtain rfl : b=w := funext fun i => (h i).1.symm
      exact ⟨rfl,fun i => ((h (i+1)).2.2).trans (congrArg (·+1) (h i).2.1),fun i => (h i).2.2⟩
    · rintro ⟨rfl,h,h'⟩ i
      exact ⟨rfl,add_right_cancel (((h' (i+1)).symm).trans (h i)),h' i⟩
  simp only [eqv]
  by_cases h : Q <;> simp [h]

end Baxter.XYZ.Honeycomb

