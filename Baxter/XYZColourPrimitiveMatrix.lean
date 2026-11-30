/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPrimitiveWords
import Baxter.XYZColourReflectedRows

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

def colourGram (x : ℕ) [NeZero x] := colourTransfer x*(colourTransfer x)ᵀ

theorem natMatrix_join {A : Type*} [Fintype A] (H K : Matrix A A ℕ) (a b c : A)
    (h : 0<H a b) (k : 0<K b c) : 0<(H*K) a c := by
  rw [Matrix.mul_apply]
  exact (Nat.mul_pos h k).trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le (H a i*K i c)) (Finset.mem_univ b))

theorem colourGram_diagonal {x : ℕ} [NeZero x] (v : BoundaryRow x) : 0<colourGram x v v := by
  obtain ⟨w,h⟩ := physical_row_successor v
  exact natMatrix_join _ _ v w v h h

theorem colourGram_path {x : ℕ} [NeZero x] (v w : BoundaryRow x) (full : ∀ a,0<rowMultiplicity v a)
    (eq : rowMultiplicity v=rowMultiplicity w) : ∃ m,0<(colourGram x^m) v w := by
  classical
  let G := colourGram x
  have present (a) : a∈cutWord v := List.count_pos_iff.mp (by rw [cutWord_count]; exact full a)
  have path (s : List CarryColour) (p : Relation.ReflTransGen AdjacentSwap (cutWord v) s) :
      ∃ u : BoundaryRow x,cutWord u=s ∧ ∃ m,0<(G^m) v u := by
    induction p with
    | refl => exact ⟨v,rfl,0,by simp⟩
    | @tail s t p h ih =>
      obtain ⟨u,hu,m,hm⟩ := ih
      have perm := adjacentSwap_perm h
      obtain ⟨u',hu'⟩ := exists_cutWord t (perm.length_eq.symm.trans (hu ▸ cutWord_length u))
      obtain ⟨r,q,a,b,hs,ht⟩ := h
      obtain ⟨y,hy,hy'⟩ := physical_swap_successor u u' r q a b (hu.trans hs) (hu'.trans ht)
        (fun c => hu ▸ (adjacentChain_perm p).mem_iff.mp (present c))
      have step : 0<G u u' := natMatrix_join _ _ u y u' hy hy'
      exact ⟨u',hu',m+1,by rw [pow_succ]; exact natMatrix_join _ _ v u u' hm step⟩
  obtain ⟨u,hu,m,hm⟩ := path _ (perm_adjacentChain (sector_permutation v w eq))
  exact ⟨m,cutWord_injective hu ▸ hm⟩

theorem natMatrix_pad {A : Type*} [Fintype A] [DecidableEq A] (G : Matrix A A ℕ)
    (diag : ∀ i,0<G i i) {m r : ℕ} (h : m≤r) {a b : A} (hm : 0<(G^m) a b) : 0<(G^r) a b := by
  induction h with
  | refl => exact hm
  | step _ ih => rw [pow_succ]; exact natMatrix_join _ _ a b b ih (diag b)

/-- At some common strictly positive power the original physical transfer
joins every pair of rows with the same strictly positive populations. -/
theorem physical_population_power (x : ℕ) [NeZero x] :
    ∃ N,0<N ∧ ∀ v w : BoundaryRow x,(∀ a,0<rowMultiplicity v a) →
      rowMultiplicity v=rowMultiplicity w → 0<(colourTransfer x^N) v w := by
  classical
  let G := colourGram x
  let M (s : BoundaryRow x × BoundaryRow x) := if h : (∀ a,0<rowMultiplicity s.1 a) ∧
      rowMultiplicity s.1=rowMultiplicity s.2 then (colourGram_path s.1 s.2 h.1 h.2).choose else 0
  let B := Finset.univ.sup M+1
  have hx : 0<x := Nat.pos_of_ne_zero (NeZero.ne x)
  refine ⟨(2*x)*B,by dsimp [B]; positivity,?_⟩
  intro v w full eq
  rw [pow_mul,reflected_transfer_power,←pow_mul]
  have hM : 0<(G^(M (v,w))) v w := by
    simpa only [M,dif_pos (And.intro full eq)] using (colourGram_path v w full eq).choose_spec
  apply natMatrix_pad G colourGram_diagonal _ hM
  have hs : M (v,w)≤Finset.univ.sup M := Finset.le_sup (Finset.mem_univ _)
  exact (Nat.le_succ_of_le hs).trans (Nat.le_mul_of_pos_left B hx)

end Baxter.XYZ.Honeycomb

