/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechTwistProfile
import Baxter.XYZCechAmbientBoxes
import Baxter.XYZCechOrdinary

/-! The exterior-subset column of the physical differential has the
black and white occupations used by the ordinary support theorem. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

omit [NeZero x] [NeZero y] in
theorem subset_axes (S : Finset (Fin k)) (v : LaurentIndex n) :
    axesAt (spinTwist e index S) v =
      List.ofFn (spinAxis e (sideOccupation index S false) (sideOccupation index S true) v) := by
  unfold axesAt spinAxis
  simp only [twist_subset]

theorem uniform_of_diagonal (S : Finset (Fin k)) (v : LaurentIndex n)
    (h : harmonicAt (axesAt (spinTwist e index S) v) S.card) : uniformSubset index S := by
  rw [subset_axes] at h
  obtain ⟨ha,hq⟩ := harmonic_spin_box _ _ _ _ _ h
  have he := degree_subset index S
  exact (ambient_degree_zero _ _ ha).mp (by omega)

/-- At a nonempty uniform occupation every spin has twist −2 and at
least one endpoint type carries precisely one of the two parity rows. -/
theorem uniform_top (S : Finset (Fin k)) (hS : uniformSubset index S) (hs : S.card ≠ 0) :
    spinTwist e index S = spinDegree (fun _ => false) ∧
      ∃ v : Cell x y × Bool, ∃ b : Bool,
        index.symm (v,b) ∈ S ∧ index.symm (v,!b) ∉ S := by
  classical
  obtain ⟨c,hb,hw⟩ := hS
  have hn : c ≠ 0 := by
    rintro rfl
    have he := degree_subset index S
    simp [exteriorDegree,hb,hw] at he
    omega
  have hc : c = 1 ∨ c = 2 := by fin_cases c <;> simp_all
  constructor
  · funext i
    rw [twist_subset]
    rcases hc with rfl|rfl <;> simp [edgeLoad,hb,hw,spinDegree,show -(2:Fin 3)=1 by decide]
  · rcases hc with rfl|rfl
    · exact ⟨(0,false),occupation_one index S (0,false) (hb 0)⟩
    · exact ⟨(0,true),occupation_one index S (0,true) (hw 0)⟩

/-- The ordinary page on total degree zero has only the physical column
and the exterior column containing the two complementary high profiles. -/
theorem diagonal_subset_positions (S : Finset (Fin k)) (v : LaurentIndex n)
    (h : harmonicAt (axesAt (spinTwist e index S) v) S.card) :
    S.card = 0 ∨ S.card = 3*(x*y) := by
  rw [subset_axes] at h
  obtain ⟨ha,hq⟩ := harmonic_spin_box _ _ _ _ _ h
  have he := degree_subset index S
  obtain ⟨c,hb,hw⟩ := (ambient_degree_zero _ _ ha).mp (by omega)
  unfold exteriorDegree at he
  rw [← he]
  simp only [hb,hw,Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul]
  rcases occupation_values c with ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ | ⟨a,b,_,_⟩ <;> rw [a,b] <;>
    generalize x*y=m <;> simp <;> omega

theorem ordinary_diagonal_acyclic (S : Finset (Fin k)) (hn : S.card ≠ 0) (hh : S.card ≠ 3*(x*y))
    (v : laurentCycles (spinTwist e index S) S.card) :
    v.val ∈ laurentBoundaries _ S.card := by
  apply (ordinary_kernel _ _ v).mp
  apply Subtype.ext
  ext m
  apply cubeExtract_eq_zero _ _ (v.val m) (v.property.1 m)
  intro h
  exact hh ((diagonal_subset_positions e index S m h).resolve_left hn)

theorem incoming_subset_positions (hx : 2 ≤ x) (hy : 2 ≤ y)
    (S : Finset (Fin k)) (v : LaurentIndex n)
    (h : harmonicAt (axesAt (spinTwist e index S) v) ((S.card:ℤ)-1)) :
    S.card = 1 ∨ S.card = 3*(x*y)+1 ∨ S.card+2 = 3*(x*y) := by
  rw [subset_axes] at h
  obtain ⟨ha,hq⟩ := harmonic_spin_box _ _ _ _ _ h
  have he := degree_subset index S
  simpa only [he] using ambient_incoming_positions _ _ hx hy ha (by omega)

theorem incoming_subset_types (hx : 2 ≤ x) (hy : 2 ≤ y)
    (S : Finset (Fin k)) (v : LaurentIndex n)
    (h : harmonicAt (axesAt (spinTwist e index S) v) ((S.card:ℤ)-1)) :
    S.card = 1 ∨ (S.card = 3*(x*y)+1 ∧ doubledSubset index S) ∨
      (S.card+2 = 3*(x*y) ∧ missingSubset index S) := by
  rw [subset_axes] at h
  obtain ⟨ha,hq⟩ := harmonic_spin_box _ _ _ _ _ h
  have he := degree_subset index S
  let B := sideOccupation index S false
  let W := sideOccupation index S true
  have labels := ambient_minus_one_labels B W hx hy ha (by dsimp [B,W]; omega)
  change (∑ u,(B u).val) + (∑ u,(W u).val) = S.card at he
  obtain ⟨c,⟨u,hu,ho,hw⟩ | ⟨u,hu,ho,hb⟩⟩ := labels
  · have H := sum_one_exception B u c ho
    rw [hu] at H
    simp only [hw,Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul] at he
    rcases occupation_values c with ⟨a,b,c₁,_⟩ | ⟨a,b,c₁,_⟩ | ⟨a,b,c₁,_⟩
    · left; rw [c₁,a] at H; rw [b] at he; generalize x*y=m at H he ⊢; simp at H he; omega
    · right; left
      exact ⟨by rw [c₁,a] at H; rw [b] at he; generalize x*y=m at H he ⊢; simp at H he; omega, false,u,hu.trans (Fin.ext c₁),
        fun w h => (ho w h).trans (Fin.ext a),fun w => (hw w).trans (Fin.ext b)⟩
    · right; right
      exact ⟨by rw [c₁,a] at H; rw [b] at he; generalize x*y=m at H he ⊢; simp at H he; omega, false,u,hu.trans (Fin.ext c₁),
        fun w h => (ho w h).trans (Fin.ext a),fun w => (hw w).trans (Fin.ext b)⟩
  · have H := sum_one_exception W u (-c) ho
    rw [hu] at H
    simp only [hb,Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul] at he
    rcases occupation_values c with ⟨a,b,_,c₁⟩ | ⟨a,b,_,c₁⟩ | ⟨a,b,_,c₁⟩
    · left; rw [c₁,b] at H; rw [a] at he; generalize x*y=m at H he ⊢; simp at H he; omega
    · right; right
      exact ⟨by rw [c₁,b] at H; rw [a] at he; generalize x*y=m at H he ⊢; simp at H he; omega, true,u,hu.trans (Fin.ext c₁),
        fun w h => (ho w h).trans (Fin.ext b),fun w => (hb w).trans (Fin.ext a)⟩
    · right; left
      exact ⟨by rw [c₁,b] at H; rw [a] at he; generalize x*y=m at H he ⊢; simp at H he; omega, true,u,hu.trans (Fin.ext c₁),
        fun w h => (ho w h).trans (Fin.ext b),fun w => (hb w).trans (Fin.ext a)⟩

/-- The same calculation on the higher incoming diagonal is already a
statement about vertical range membership. -/
theorem ordinary_incoming_acyclic (hx : 2 ≤ x) (hy : 2 ≤ y) (S : Finset (Fin k))
    (h₁ : S.card ≠ 1) (h₂ : S.card ≠ 3*(x*y)+1) (h₃ : S.card+2 ≠ 3*(x*y))
    (v : laurentCycles (spinTwist e index S) ((S.card:ℤ)-1)) :
    v.val ∈ laurentBoundaries _ ((S.card:ℤ)-1) := by
  apply (ordinary_kernel _ _ v).mp
  apply Subtype.ext
  ext m
  apply cubeExtract_eq_zero _ _ (v.val m) (v.property.1 m)
  intro h
  rcases incoming_subset_positions e index hx hy S m h with he|he|he
  · exact h₁ he
  · exact h₂ he
  · exact h₃ he

end Baxter.XYZ.Cech
