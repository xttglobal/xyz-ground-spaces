/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSpaces
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

noncomputable section
namespace Baxter.XYZ
namespace Honeycomb
open scoped Classical

variable {x y : ℕ}

def blackAt (w : Cell x y) (d : Fin 3) := (honeycombFace (w,true) d).1

theorem white_inverse (w : Cell x y) (d : Fin 3) :
    whiteEnd (honeycombFace (w,true) d) = w := by
  fin_cases d <;> simp [honeycombFace, whiteEnd, Matrix.cons_val]

theorem black_inverse (e : Edge x y) :
    honeycombFace (whiteEnd e,true) e.2 = e := by
  rcases e with ⟨u,d⟩
  fin_cases d <;> simp [honeycombFace, whiteEnd, Matrix.cons_val]

theorem blackAt_injective [Fact (1 < x)] [Fact (1 < y)] (w : Cell x y) :
    Function.Injective (blackAt w) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [blackAt, honeycombFace, Matrix.cons_val,
    Prod.ext_iff] at h ⊢

theorem whiteEnd_injective [Fact (1 < x)] [Fact (1 < y)] (u : Cell x y) :
    Function.Injective (fun d => whiteEnd (u,d)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [whiteEnd, Matrix.cons_val, Prod.ext_iff, sub_eq_add_neg] at h ⊢

def residual (M : Matching x y) (u w : Cell x y) : Prop :=
  ∃ d : Fin 3, (u,d) ∉ M.val ∧ whiteEnd (u,d) = w

theorem residual_white_iff (M : Matching x y) (u w : Cell x y) :
    residual M u w ↔ ∃ d, honeycombFace (w,true) d ∉ M.val ∧ blackAt w d = u := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    have he := black_inverse (u,d)
    refine ⟨d,?_,?_⟩
    · simpa only [he] using hd
    · exact congrArg Prod.fst he
  · rintro ⟨d,hd,rfl⟩
    exact ⟨d,hd,white_inverse w d⟩

theorem residual_adj (M : Matching x y) {u w : Cell x y} (h : residual M u w) :
    (complementGraph M).Adj (u,false) (w,true) := by
  obtain ⟨d,hd,rfl⟩ := h
  exact ⟨(u,d),hd,Or.inl ⟨rfl,rfl⟩⟩

variable [NeZero x] [NeZero y]

omit [NeZero x] [NeZero y] in
private theorem residual_degree {α : Type*} [Fintype α] [DecidableEq α]
    (edge : Fin 3 → Edge x y) (M : Matching x y)
    (matchOne : ∃! d, edge d ∈ M.val) (opp : Fin 3 → α) (ho : Function.Injective opp) :
    (Finset.univ.filter (fun u : α => ∃ d, edge d ∉ M.val ∧ opp d = u)).card = 2 := by
  classical
  obtain ⟨a,ha,hu⟩ := matchOne
  have iff_mem (d) : edge d ∈ M.val ↔ d = a := ⟨hu d, fun h => h ▸ ha⟩
  have eq : (Finset.univ.filter (fun u : α => ∃ d, edge d ∉ M.val ∧ opp d = u)) =
      (Finset.univ.erase a).image opp := by
    ext u; simp [iff_mem]
  rw [eq, Finset.card_image_of_injective _ ho, Finset.card_erase_of_mem (by simp)]
  decide

variable [Fact (1 < x)] [Fact (1 < y)]

theorem residual_left_degree (M : Matching x y) (u : Cell x y) :
    (Finset.univ.filter (residual M u)).card = 2 := by
  classical
  rw [← residual_degree (fun d => (u,d)) M (M.property (u,false)) _ (whiteEnd_injective u)]
  congr 1
  ext w
  simp [residual]

theorem residual_right_degree (M : Matching x y) (w : Cell x y) :
    (Finset.univ.filter (fun u => residual M u w)).card = 2 := by
  classical
  simp_rw [residual_white_iff]
  exact residual_degree (honeycombFace (w,true)) M (M.property (w,true)) _ (blackAt_injective w)

/-- Hall's condition follows by counting the two residual edges at each black
vertex, with at most two such edges arriving at each neighbouring white. -/
theorem companion (M : Matching x y) :
    ∃ p : Equiv.Perm (Cell x y), ∀ u, residual M u (p u) := by
  classical
  obtain ⟨f,hf,he⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective (residual M)).mp (by
    intro A
    let B := Finset.univ.filter (fun w => ∃ u ∈ A, residual M u w)
    change A.card ≤ B.card
    have low (u) (hu : u ∈ A) : 2 ≤ (B.bipartiteAbove (residual M) u).card := by
      rw [← residual_left_degree M u]
      apply Finset.card_le_card
      intro w hw
      have h := (Finset.mem_filter.mp hw).2
      exact (Finset.mem_bipartiteAbove _).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,h⟩,h⟩
    have high (w) (_ : w ∈ B) : (A.bipartiteBelow (residual M) w).card ≤ 2 := by
      rw [← residual_right_degree M w]
      apply Finset.card_le_card
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_bipartiteBelow _ |>.mp hu).2⟩
    have h := Finset.card_mul_le_card_mul _ low high
    omega)
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,he⟩

end Honeycomb
end Baxter.XYZ
