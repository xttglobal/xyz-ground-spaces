/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZLattices
import Mathlib.Data.Finset.Card

noncomputable section
namespace Baxter.XYZ
variable {A : Type*} [Fintype A] [DecidableEq A]

def colourSites (c : A → Fin 3) (a : Fin 3) : Finset A := Finset.univ.filter (fun i => c i=a)

def downSites (c : A → Fin 3) (s : Word A) (a : Fin 3) : Finset A :=
  (colourSites c a).filter (fun i => s i=true)

def counts (c : A → Fin 3) (s : Word A) (a : Fin 3) := (downSites c s a).card

omit [DecidableEq A] in
@[simp] theorem mem_downSites (c : A → Fin 3) (s : Word A) (a : Fin 3) (i : A) :
    i ∈ downSites c s a ↔ c i=a ∧ s i=true := by simp [downSites,colourSites]

omit [DecidableEq A] in
theorem counts_le (c : A → Fin 3) (s : Word A) (a : Fin 3) :
    counts c s a ≤ (colourSites c a).card := Finset.card_le_card (Finset.filter_subset ..)

private theorem counts_swap (c : A → Fin 3) (s : Word A) (a b : A) (h : c a=c b) :
    counts c (s ∘ Equiv.swap a b) = counts c s := by
  funext d
  have hc (i : A) : c (Equiv.swap a b i) = c i := by
    by_cases ha : i=a
    · subst i; simpa using h.symm
    by_cases hb : i=b
    · subst i; simpa using h
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have he : (downSites c s d).map (Equiv.swap a b).toEmbedding =
      downSites c (s ∘ Equiv.swap a b) d := by
    ext i
    simp [Finset.mem_map_equiv,hc]
  rw [counts, ← he, Finset.card_map]
  rfl

omit [DecidableEq A] in
private theorem find_opposite (c : A → Fin 3) {s t : Word A} (he : counts c s = counts c t)
    {a : A} (ha : s a ≠ t a) :
    ∃ b, c b = c a ∧ s b = t a ∧ t b = s a := by
  have find (s t : Word A) (hs : s a=true) (ht : t a=false)
      (hc : counts c s = counts c t) : ∃ b, c b=c a ∧ s b=false ∧ t b=true := by
    have hcard := congrFun hc (c a)
    have hn : ¬ downSites c t (c a) ⊆ downSites c s (c a) := by
      intro h
      have eq := Finset.eq_of_subset_of_card_le h hcard.le
      have ha' : a ∈ downSites c s (c a) := by simp [hs]
      rw [← eq] at ha'
      simp [ht] at ha'
    obtain ⟨b,hb1,hb2⟩ := Finset.not_subset.mp hn
    rw [mem_downSites] at hb1 hb2
    exact ⟨b,hb1.1,by simpa [hb1.1] using hb2,hb1.2⟩
  cases hs : s a <;> cases ht : t a <;> simp [hs,ht] at ha
  · obtain ⟨b,hc,hb1,hb2⟩ := find t s ht hs he.symm
    exact ⟨b,hc,hb2,hb1⟩
  · exact find s t hs ht he

/-- Pairwise exchange fixes the entire amplitude on each fibre of the three
down-counts. This reduction is independent of the sizes of the colour classes. -/
theorem eq_of_same_counts (c : A → Fin 3) (v : Word A → ℂ)
    (hsym : ∀ a b, c a=c b → ∀ s, v s = v (s ∘ Equiv.swap a b))
    (s t : Word A) (he : counts c s = counts c t) : v s = v t := by
  classical
  let bad (w : Word A) := Finset.univ.filter (fun i => w i ≠ t i)
  suffices H : ∀ (m : ℕ) (w : Word A), (bad w).card=m → counts c w = counts c t → v w = v t by
    exact H _ s rfl he
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hm hw
    by_cases heq : w=t
    · rw [heq]
    obtain ⟨a,ha⟩ := Function.ne_iff.mp heq
    obtain ⟨b,hc,hb1,hb2⟩ := find_opposite c hw ha
    let w' := w ∘ Equiv.swap a b
    have hA : w' a = t a := by simpa [w'] using hb1
    have hB : w' b = t b := by simpa [w'] using hb2.symm
    have hs : bad w' ⊆ bad w := by
      intro i hi
      simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      have na : i ≠ a := fun h => hi (h ▸ hA)
      have nb : i ≠ b := fun h => hi (h ▸ hB)
      simpa [w',Equiv.swap_apply_of_ne_of_ne na nb] using hi
    have hlt : bad w' ⊂ bad w := (Finset.ssubset_iff_of_subset hs).mpr
      ⟨a,by simp [bad,ha],by simp [bad,hA]⟩
    exact (hsym a b hc.symm w).trans (ih _ (hm ▸ Finset.card_lt_card hlt) w' rfl
      ((counts_swap c _ _ _ hc.symm).trans hw))

/-- Construct one base word with prescribed counts from independent subsets
of the three colour classes. An optional forbidden subset gives spectator slices. -/
theorem exists_counts_avoiding (c : A → Fin 3) (blocked : Finset A) (r : Fin 3 → ℕ)
    (hr : ∀ a, r a ≤ ((colourSites c a) \ blocked).card) :
    ∃ s : Word A, counts c s = r ∧ ∀ i ∈ blocked, s i=false := by
  classical
  choose S hS hcard using fun a => Finset.exists_subset_card_eq (hr a)
  let s : Word A := fun i => decide (i ∈ S (c i))
  refine ⟨s,?_,?_⟩
  · funext a
    have hs : downSites c s a = S a := by
      ext i
      rw [mem_downSites]
      constructor
      · rintro ⟨h,h'⟩; simpa [s,h] using h'
      · intro h
        have hm := (Finset.mem_sdiff.mp (hS a h)).1
        have hc : c i=a := by simpa [colourSites] using hm
        exact ⟨hc,by simp [s,hc,h]⟩
    rw [counts,hs,hcard]
  · intro i hi
    simp only [s,decide_eq_false_iff_not]
    exact fun h => (Finset.mem_sdiff.mp (hS _ h)).2 hi

end Baxter.XYZ
