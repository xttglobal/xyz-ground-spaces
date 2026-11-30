/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechAmbientProfile

noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

def vertexOccupation (S : Finset (Fin k)) (v : Cell x y × Bool) : Fin 3 :=
  ⟨∑ p : Bool, if index.symm (v,p) ∈ S then 1 else 0,by
    rw [Fintype.sum_bool]
    split_ifs <;> omega⟩

def sideOccupation (S : Finset (Fin k)) (t : Bool) : Occupation x y :=
  fun u => vertexOccupation index S (u,t)

omit [NeZero x] [NeZero y] in
theorem occupation_insert (S : Finset (Fin k)) (i : Fin k) (hi : i ∉ S) (v : Cell x y × Bool) :
    (vertexOccupation index (insert i S) v).val =
      (vertexOccupation index S v).val + if (index i).1=v then 1 else 0 := by
  classical
  have entry (p : Bool) :
      (if index.symm (v,p) ∈ insert i S then 1 else 0) =
        (if index.symm (v,p) ∈ S then 1 else 0) + if (v,p) = index i then 1 else 0 := by
    by_cases h : (v,p) = index i
    · simp [h,hi]
    · have hi' : index.symm (v,p) ≠ i := fun he => h (index.symm_apply_eq.mp he)
      simp [h,hi']
  unfold vertexOccupation
  simp_rw [entry]
  rw [Finset.sum_add_distrib]
  congr 1
  rcases hv : index i with ⟨u,b⟩
  rw [Fintype.sum_bool]
  cases b <;> by_cases he : v=u <;> simp [he,Ne.symm,eq_comm]

theorem degree_subset (S : Finset (Fin k)) :
    exteriorDegree (sideOccupation index S false) (sideOccupation index S true) = S.card := by
  classical
  let hit (i : Fin k) : ℕ := if i ∈ S then 1 else 0
  have H := Equiv.sum_comp index.symm (fun i => hit i)
  have hsum : ∑ i, hit i = S.card := by simp [hit]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at H
  simp only [Fintype.sum_bool,Finset.sum_add_distrib] at H
  unfold exteriorDegree sideOccupation vertexOccupation
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  dsimp [hit] at H hsum
  omega

def uniformSubset (S : Finset (Fin k)) : Prop :=
  ∃ c : Fin 3, (∀ u, sideOccupation index S false u = c) ∧ ∀ u, sideOccupation index S true u = -c

theorem outside_pair (hx : 2 ≤ x) (hy : 2 ≤ y) (a b : Cell x y) :
    ∃ u : Cell x y, u ≠ a ∧ u ≠ b := by
  classical
  let F : Finset (Cell x y) := {a,b}
  have hs : F.card ≤ 2 := by
    calc F.card ≤ ({b} : Finset (Cell x y)).card + 1 := Finset.card_insert_le _ _
         _ = 2 := by simp
  have hN : 2 < Fintype.card (Cell x y) := by
    simp only [Fintype.card_prod,ZMod.card]
    nlinarith
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := F) (t := Finset.univ) (by simpa using (show F.card < Fintype.card (Cell x y) by omega))
  exact ⟨u,by simpa [F] using hu⟩

omit [NeZero x] [NeZero y] in
theorem occupation_one (S : Finset (Fin k)) (v : Cell x y × Bool) (hv : vertexOccupation index S v = 1) :
    ∃ b, index.symm (v,b) ∈ S ∧ index.symm (v,!b) ∉ S := by
  have he : (vertexOccupation index S v).val = 1 := congrArg Fin.val hv
  simp only [vertexOccupation,Fintype.sum_bool] at he
  by_cases h₀ : index.symm (v,false) ∈ S <;> by_cases h₁ : index.symm (v,true) ∈ S
  all_goals simp [h₀,h₁] at he
  · exact ⟨false,h₀,h₁⟩
  · exact ⟨true,h₁,h₀⟩

/-- Two uniform targets of one exterior subset differ only in the parity
choice at the same vertex. Thus a single doubled source reaches exactly
its two intended harmonic targets. -/
theorem same_face_of_uniform_removals (hx : 2 ≤ x) (hy : 2 ≤ y)
    (S T : Finset (Fin k)) (a b : Fin k) (ha : a ∉ S) (hb : b ∉ T)
    (h : insert a S = insert b T) (hS : uniformSubset index S) (hT : uniformSubset index T) :
    (index a).1 = (index b).1 := by
  obtain ⟨c,hSB,hSW⟩ := hS
  obtain ⟨d,hTB,hTW⟩ := hT
  have eq (v : Cell x y × Bool) :
      (vertexOccupation index S v).val + (if (index a).1=v then 1 else 0) =
      (vertexOccupation index T v).val + (if (index b).1=v then 1 else 0) := by
    rw [← occupation_insert index S a ha, h, occupation_insert index T b hb]
  obtain ⟨u,hu,hv⟩ := outside_pair hx hy (index a).1.1 (index b).1.1
  have neA : (index a).1 ≠ (u,false) := fun e => hu (congrArg Prod.fst e).symm
  have neB : (index b).1 ≠ (u,false) := fun e => hv (congrArg Prod.fst e).symm
  have he := eq (u,false)
  simp only [if_neg neA,if_neg neB,add_zero] at he
  change (sideOccupation index S false u).val = (sideOccupation index T false u).val at he
  have hcd : c=d := Fin.ext (by simpa [hSB,hTB] using he)
  have coinc (v : Cell x y × Bool) : vertexOccupation index S v = vertexOccupation index T v := by
    rcases v with ⟨u,_|_⟩
    · exact (hSB u).trans (hcd.trans (hTB u).symm)
    · exact (hSW u).trans ((congrArg Neg.neg hcd).trans (hTW u).symm)
  by_contra hn
  have h₀ := eq (index a).1
  simp [coinc,Ne.symm hn] at h₀

/-- The whole half-occupied sublattice is singled. On the opposite
sublattice all pairs are full except for one empty site. -/
def missingSubset (S : Finset (Fin k)) : Prop :=
  ∃ t : Bool, ∃ u : Cell x y, sideOccupation index S t u = 0 ∧
    (∀ w ≠ u, sideOccupation index S t w = 2) ∧ ∀ w, sideOccupation index S (!t) w = 1

/-- The almost-single sublattice contains one double, and every vertex
of the other sublattice carries both generators. -/
def doubledSubset (S : Finset (Fin k)) : Prop :=
  ∃ t : Bool, ∃ u : Cell x y, sideOccupation index S t u = 2 ∧
    (∀ w ≠ u, sideOccupation index S t w = 1) ∧ ∀ w, sideOccupation index S (!t) w = 2

include e in
theorem spin_count : n = 3*(x*y) := by
  have he := Fintype.card_congr e
  simpa [Fintype.card_prod,ZMod.card,Nat.mul_comm] using he

end Baxter.XYZ.Cech
