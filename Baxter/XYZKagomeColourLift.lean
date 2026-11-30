/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeGlobalPhase
import Baxter.XYZMatchingCount

noncomputable section
namespace Baxter.XYZ

private theorem unordered_mem {α : Type*} (a : Fin 3 → α) (j : Fin 3) :
    a j ∈ unorderedThree a := by fin_cases j <;> simp [unorderedThree]

private theorem unordered_mem_iff {α : Type*} (a : Fin 3 → α) (b : α) :
    b ∈ unorderedThree a ↔ ∃ i, b = a i := by
  simp [unorderedThree,Fin.exists_fin_succ]

private theorem unordered_nodup {α : Type*} (a : Fin 3 → α) :
    (unorderedThree a).Nodup ↔ Function.Injective a := by
  simp [unorderedThree]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩ i j h
    fin_cases i <;> fin_cases j <;> grind
  · intro h
    exact ⟨⟨h.ne (by decide),h.ne (by decide)⟩,h.ne (by decide)⟩

private theorem unique_mask : ∀ p : Fin 3 → Bool,
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) = 1 →
      ∃! j, p j = true := by unfold ExistsUnique; decide

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1 < x)] [Fact (1 < y)]

private theorem repeated_classes {α : Type*} (g : Edge x y → α) (A B : α)
    (h : ∀ v : Cell x y × Bool, unorderedThree (g ∘ honeycombFace v) = {A,B,B}) :
    ∃ (c : Edge x y → Fin 3) (a : Fin 3 → α), Proper c ∧ ∀ e, g e = a (c e) := by
  classical
  have hr (e : Edge x y) : g e = A ∨ g e = B := by
    have he := unordered_mem (g ∘ honeycombFace (e.1,false)) e.2
    rw [h] at he
    simpa [honeycombFace] using he
  by_cases hAB : A = B
  · exact ⟨Prod.snd,fun _ => B,fun _ => fun _ _ h => h, fun e => (hr e).elim (·.trans hAB) id⟩
  have hu (v : Cell x y × Bool) : ∃! j, g (honeycombFace v j)=A := by
    have hc := congrArg (Multiset.count A) (h v)
    simp [unorderedThree, Multiset.count_cons, hAB] at hc
    simpa using unique_mask (fun j => decide (g (honeycombFace v j)=A)) (by
      simpa [Multiset.count_singleton,eq_comm,add_comm,add_assoc,add_left_comm] using hc)
  let M : Matching x y := ⟨Finset.univ.filter (fun e => g e = A),
    fun v => by simpa using hu v⟩
  let C := Honeycomb.reference M
  refine ⟨C.val.val,fun j => if j=0 then A else B,C.val.property,?_⟩
  intro e
  have hm : C.val.val e = 0 ↔ g e = A := by simpa [M] using Honeycomb.zero_iff C e
  by_cases hz : C.val.val e = 0
  · simp [hz,hm.mp hz]
  · simp [hz,(hr e).resolve_left (mt hm.mpr hz)]

/-- Any assignment of projective labels with constant multiset on all faces
lifts to a proper three-colouring, even when the multiset has a repeated label. -/
theorem kagome_colour_lift {α : Type*} (g : Edge x y → α) (a : Fin 3 → α)
    (h : ∀ v : Cell x y × Bool, unorderedThree (g ∘ honeycombFace v) = unorderedThree a) :
    ∃ (c : Edge x y → Fin 3) (b : Fin 3 → α), Proper c ∧ ∀ e, g e = b (c e) := by
  classical
  by_cases hinj : Function.Injective a
  · have he (e : Edge x y) : ∃ j, g e = a j := by
      apply (unordered_mem_iff a _).mp
      rw [← h (e.1,false)]
      exact unordered_mem (g ∘ honeycombFace (e.1,false)) e.2
    choose c hc using he
    refine ⟨c,a,?_,hc⟩
    intro v i j hij
    have hg := (unordered_nodup (g ∘ honeycombFace v)).mp ((h v).symm ▸ (unordered_nodup a).mpr hinj)
    apply hg
    change g _ = g _
    rw [hc (honeycombFace v i),hc (honeycombFace v j)]
    exact congrArg a hij
  · have hr : a 0 = a 1 ∨ a 0 = a 2 ∨ a 1 = a 2 := by
      simp [← unordered_nodup,unorderedThree] at hinj
      tauto
    rcases hr with ha | ha | ha
    · apply repeated_classes g (a 2) (a 1)
      intro v
      rw [h]
      simp [unorderedThree,ha]
      exact (congrArg (Multiset.cons (a 1)) (Multiset.pair_comm (a 1) (a 2))).trans
        (Multiset.cons_swap (a 1) (a 2) {a 1})
    · apply repeated_classes g (a 1) (a 2)
      intro v
      rw [h]
      simp [unorderedThree,ha]
      exact Multiset.cons_swap ..
    · apply repeated_classes g (a 0) (a 2)
      intro v
      rw [h]
      simp [unorderedThree,ha]

end Baxter.XYZ
