/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechTopRows
import Baxter.XYZCechSamplePivots
import Baxter.XYZCechUpperSupport

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ}

/-- Residues outside the two designated words at g vanish. -/
def topPivots (g : Face (Fin n)) (d : LaurentIndex n) : Submodule ℂ (Top d) where
  carrier := {a | ∀ m ∈ gap d, ¬KoszulTensor.isPivot (split g (gapBits m)).1 →
    ((topCohomology d) a).val m = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb m hm hn := by simp [ha m hm hn,hb m hm hn]
  smul_mem' t a ha m hm hn := by simp [ha m hm hn]

theorem mem_topPivots_mk (g : Face (Fin n)) (d : LaurentIndex n) (a : Laurent (Fin n)) :
    Submodule.Quotient.mk a ∈ topPivots g d ↔ samplePivot g d a := by
  change (∀ m ∈ gap d, _ → (residue d a).val m = 0) ↔ _
  simp only [samplePivot,residue_apply]
  exact forall_congr' (fun m => forall_congr' (fun h => by rw [if_pos h]))

variable (e : Fin n ≃ Edge x y)

theorem top_pair_preimage (u : Cell x y × Bool) (z : ℂ)
    (S : Fin n → Bool) (hS : ∀ j, S (numberedFace e u j) = false)
    (d d' : LaurentIndex n) (hw : d' = addPowers d (rowWidth e u))
    (hd : d' = spinDegree S) (t : Bool → Top d') :
    ∃ b ∈ topPivots (numberedFace e u) d, ∀ p, topRowBetween e z u p d d' hw b = t p := by
  obtain ⟨c,hc,hp⟩ := sampled_pair_preimage e u z S hS d d' hw hd t
  exact ⟨topSample _ c.val,(mem_topPivots_mk ..).mpr hp,fun p => (topSample_row ..).symm.trans (hc p)⟩

theorem top_row_preserves_pivots (u : Cell x y × Bool) (g : Face (Fin n)) (z : ℂ)
    (disj : ∀ i j, g i ≠ numberedFace e u j) (p : Bool)
    (S : Fin n → Bool) (hS : ∀ j, S (numberedFace e u j) = false)
    (d d' : LaurentIndex n) (hw : d' = addPowers d (rowWidth e u))
    (hd : d' = spinDegree S) {v : Top d} (hv : v ∈ topPivots g d) :
    topRowBetween e z u p d d' hw v ∈ topPivots g d' := by
  obtain ⟨c,rfl⟩ := topSample_onto_cycles d v
  rw [←topSample_row]
  apply (mem_topPivots_mk ..).mpr
  exact sampled_row_preserves_pivots e u g z disj p S hS d d' hw hd c.val ((mem_topPivots_mk ..).mp hv)

theorem top_rows_detect (u : Cell x y × Bool) (z : ℂ)
    (S : Fin n → Bool) (hS : ∀ j, S (numberedFace e u j) = false)
    (d d' : LaurentIndex n) (hw : d' = addPowers d (rowWidth e u))
    (hd : d' = spinDegree S) (v : Top d) (hv : v ∈ topPivots (numberedFace e u) d)
    (hz : ∀ p, topRowBetween e z u p d d' hw v = 0) : v = 0 := by
  revert hw hz
  subst d'
  intro hw hz
  have he := hw.symm.trans (doubled_face_width e u S hS)
  have de : d = spinDegree (addFace (numberedFace e u) S) :=
    funext (fun i => add_right_cancel (congrFun he i))
  subst d
  obtain ⟨c,rfl⟩ := topSample_onto_cycles _ v
  apply faceKoszul_pivot_detects z _ S hS
  · exact (samplePivot_iff ..).mp ((mem_topPivots_mk ..).mp hv)
  · funext p
    rw [topSample_face]
    cases p <;> simp <;> rw [topSample_row,hz]

variable [NeZero x] [NeZero y]
variable (index : Fin k ≃ (Cell x y × Bool) × Bool)

theorem one_double_top_absent (hx : 2 ≤ x) (hy : 2 ≤ y) (U : Finset (Fin k))
    (hc : U.card = n+1) (hu : ¬doubledSubset index U) (v : Top (spinTwist e index U)) : v=0 := by
  obtain ⟨c,rfl⟩ := topSample_onto_cycles _ v
  apply (topSample_exact _ c).mpr
  apply (ordinary_kernel _ _ c).mp
  apply Subtype.ext
  ext m
  apply cubeExtract_eq_zero _ n (c.val m) (c.property.1 m)
  intro hh
  have hn := spin_count e
  have hpos : 0 < x*y := by positivity
  have eq : (U.card:ℤ)-1 = n := by omega
  rcases incoming_subset_types e index hx hy U m (by simpa only [eq] using hh) with h|h|h
  · omega
  · exact hu h.2
  · omega

omit [NeZero x] [NeZero y] in
/-- A distinct same-colour face leaves all three target coordinates free of the former double. -/
theorem disjoint_regular (d g : Cell x y × Bool) (hs : g.2=d.2) (hn : g≠d) (j : Fin 3) :
    regularSpins e d (numberedFace e g j) = false := by
  have h (i : Fin 3) := disjoint_faces e d g hs hn j i
  have h' (i : Fin 3) : e (numberedFace e g j) ≠ honeycombFace d i := by
    intro he
    exact h i (e.eq_symm_apply.mpr he)
  simp [regularSpins,rowWidth,h']

end Baxter.XYZ.Cech
