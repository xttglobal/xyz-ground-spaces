/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKoszulIncidenceSupport
import Baxter.XYZSpaces

namespace Baxter.XYZ.KoszulIncidence

variable {x y : ℕ}

/-- Number of white Koszul generators incident to a black elliptic factor. -/
def incident (r : Cell x y → ℕ) (u : Cell x y) := r u + r (left u) + r (down u)

/-- The white endpoints of the three honeycomb edges at a black vertex
give the incident degree used by the Koszul complex. -/
theorem incident_eq_edges (r : Cell x y → ℕ) (u : Cell x y) :
    incident r u = ∑ d, r (whiteEnd (honeycombFace (u,false) d)) := by
  simp [incident, Fin.sum_univ_three, honeycombFace, whiteEnd, left, down, Matrix.cons_val,
    Nat.add_assoc]

/-- The opposite corner of a 2-by-2 block supplies the white vertex disjoint
from a prescribed black vertex in the (m,m−1) row, including the 2-by-2 torus. -/
theorem exists_nonincident_white (hx : 2 ≤ x) (hy : 2 ≤ y) (u : Cell x y) :
    ∃ w : Cell x y, ∀ d : Fin 3, whiteEnd (honeycombFace (u,false) d) ≠ w := by
  letI : Nontrivial (ZMod x) := ZMod.nontrivial_iff.mpr (by omega)
  letI : Nontrivial (ZMod y) := ZMod.nontrivial_iff.mpr (by omega)
  rcases u with ⟨a,b⟩
  refine ⟨(a-1,b-1),?_⟩
  intro d
  fin_cases d <;> simp [honeycombFace, whiteEnd, Matrix.cons_val, Prod.mk.injEq, eq_sub_iff_add_eq]

/-- Local numerical conditions for a surviving Künneth summand.
At residual degree zero, only the three-single pattern gives the trivial bundle. -/
structure Admissible (r q : Cell x y → ℕ) : Prop where
  white : ∀ u, r u ≤ 2
  black : ∀ u, q u ≤ 1
  below : ∀ u, incident r u < 3 → q u = 0
  above : ∀ u, 3 < incident r u → q u = 1
  equal : ∀ u, incident r u = 3 → r u = 1 ∧ r (left u) = 1 ∧ r (down u) = 1

def cost (r q : Cell x y → ℕ) (u : Cell x y) := incident r u - 3*q u

theorem Admissible.cost_add {r q : Cell x y → ℕ} (h : Admissible r q) (u : Cell x y) :
    cost r q u + 3*q u = incident r u := by
  unfold cost
  have := h.black u
  by_cases hlt : incident r u < 3
  · rw [h.below u hlt]
    simp
  · omega

private theorem zero_pattern {r q : Cell x y → ℕ} (h : Admissible r q) (u : Cell x y)
    (hc : cost r q u = 0) :
    (r u = 0 ∧ r (left u) = 0 ∧ r (down u) = 0 ∧ q u = 0) ∨
    (r u = 1 ∧ r (left u) = 1 ∧ r (down u) = 1 ∧ q u = 1) := by
  have he := h.cost_add u
  have hq := h.black u
  rcases Nat.eq_zero_or_pos (q u) with hz | hp
  · left
    unfold incident at he
    omega
  · obtain ⟨a,b,c⟩ := h.equal u (by omega)
    exact Or.inr ⟨a,b,c,by omega⟩

variable [NeZero x] [NeZero y]

theorem sum_cost (r q : Cell x y → ℕ) (h : Admissible r q) :
    (∑ u, cost r q u) + 3*(∑ u, q u) = 3*(∑ u, r u) := by
  have hl : (∑ u, r (left u)) = ∑ u, r u := by
    simpa [left, Prod.add_def, sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight ((-1,0) : Cell x y)) r
  have hd : (∑ u, r (down u)) = ∑ u, r u := by
    simpa [down, Prod.add_def, sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight ((0,-1) : Cell x y)) r
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => h.cost_add u)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, incident, hl, hd] at H
  omega

theorem total_degree_nonpositive (r q : Cell x y → ℕ) (h : Admissible r q) :
    (∑ u, q u) ≤ ∑ u, r u := by
  have := sum_cost r q h
  omega

/-- The diagonal of total hypercohomological degree zero, including the labels
of every nonvanishing summand. -/
theorem degree_zero (r q : Cell x y → ℕ) (h : Admissible r q) (hd : ∑ u, r u = ∑ u, q u) :
    (∀ u, r u = 0 ∧ q u = 0) ∨ (∀ u, r u = 1 ∧ q u = 1) := by
  have he := sum_cost r q h
  have hs : ∑ u, cost r q u = 0 := by omega
  have hc (u) : cost r q u = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs u (Finset.mem_univ _)
  by_cases hp : ∃ u, 0 < r u
  · obtain ⟨a,ha⟩ := hp
    have hh : ∀ u, 0 < r u → 0 < r (left u) ∧ 0 < r (down u) := by
      intro u hu
      rcases zero_pattern h u (hc u) with ⟨h0,_⟩ | ⟨_,hl,hd',_⟩ <;> omega
    have hall := full_of_predecessors (fun u => 0 < r u) hh ha
    right
    intro u
    have := hall u
    rcases zero_pattern h u (hc u) with ⟨h0,_⟩ | ⟨hr,_,_,hq⟩ <;> omega
  · left
    push Not at hp
    intro u
    have := hp u
    rcases zero_pattern h u (hc u) with ⟨h0,_,_,hq⟩ | ⟨h1,_⟩ <;> omega

private theorem single_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ)
    (hs : ∑ u, f u = 1) : ∃ d, f d = 1 ∧ ∀ u ≠ d, f u = 0 := by
  obtain ⟨d,hd⟩ : ∃ d, f d ≠ 0 := by
    by_contra! h
    simp [h] at hs
  have he := Finset.sum_erase_add Finset.univ f (Finset.mem_univ d)
  have hall : ∑ u ∈ Finset.univ.erase d, f u = 0 := by omega
  refine ⟨d, by omega, ?_⟩
  intro u hu
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hall u (by simp [hu])

private theorem no_double (hx : 2 ≤ x) (hy : 2 ≤ y) (r q : Cell x y → ℕ)
    (h : Admissible r q) (h1 : ∀ u, r u ≤ 1) (htq : ∑ u, r u = (∑ u, q u) + 1) :
    (∃ d, r d = 1 ∧ (∀ u ≠ d, r u = 0) ∧ ∀ u, q u = 0) ∨
    (∃ d, (∀ u, r u = 1) ∧ q d = 0 ∧ ∀ u ≠ d, q u = 1) := by
  have hfull (u : Cell x y) (hq : q u = 1) :
      r u = 1 ∧ r (left u) = 1 ∧ r (down u) = 1 := by
    have hl := h1 (left u)
    have hd := h1 (down u)
    have ha := h1 u
    apply h.equal
    have he : 3 ≤ incident r u := by
      by_contra! hlt
      have := h.below u hlt
      omega
    unfold incident at he ⊢
    omega
  have hle (u : Cell x y) : q u ≤ r u := by
    have hb := h.black u
    by_cases he : q u = 1
    · rw [he,(hfull u he).1]
    · omega
  let f := fun u => r u - q u
  have ha (u : Cell x y) : f u + q u = r u := Nat.sub_add_cancel (hle u)
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => ha u)
  rw [Finset.sum_add_distrib] at he
  change (∑ u, f u) + (∑ u, q u) = (∑ u, r u) at he
  rw [htq] at he
  obtain ⟨d,hfd,ho⟩ := single_mass f (by omega)
  have hrd : r d = 1 := by have := ha d; have := h1 d; omega
  have hqd : q d = 0 := by have := ha d; omega
  have hsame (u) (hu : u ≠ d) : r u = q u := by have := ha u; have := ho u hu; omega
  by_cases H : ∃ a ≠ d, r a = 1
  · right
    obtain ⟨a,had,hra⟩ := H
    have hc (u) (hu : u ≠ d) (hru : r u = 1) : r (left u) = 1 ∧ r (down u) = 1 :=
      (hfull u ((hsame u hu).symm.trans hru)).2
    have hall (u) : r u = 1 := by
      by_cases he : u = d
      · exact he ▸ hrd
      · exact full_off_one hx hy d (fun s => r s = 1) hc had hra he
    exact ⟨d,hall,hqd,fun u hu => (hsame u hu).symm.trans (hall u)⟩
  · left
    push Not at H
    have hz (u) (hu : u ≠ d) : r u = 0 := by have := h1 u; have := H u hu; omega
    exact ⟨d,hrd,hz,fun u => by
      by_cases hu : u = d
      · exact hu ▸ hqd
      · exact (hsame u hu).symm.trans (hz u hu)⟩

/-- A doubled white uses the whole three-unit cost budget at exactly its three
incident black cells. All remaining whites are single and all black labels are one. -/
theorem single_double (hx : 2 ≤ x) (hy : 2 ≤ y) (r q : Cell x y → ℕ)
    (h : Admissible r q) (htq : ∑ u, r u = (∑ u, q u) + 1) (d : Cell x y) (hd : r d = 2) :
    ((∀ u ≠ d, r u = 1) ∧ ∀ u, q u = 1) ∧
    (∀ u, cost r q u = (if u = d then 1 else 0) +
      (if u = right d then 1 else 0) + (if u = up d then 1 else 0)) := by
  classical
  letI : Nontrivial (ZMod x) := ZMod.nontrivial_iff.mpr (by omega)
  letI : Nontrivial (ZMod y) := ZMod.nontrivial_iff.mpr (by omega)
  have hpos (u) (hu : r u = 2 ∨ r (left u) = 2 ∨ r (down u) = 2) : 0 < cost r q u := by
    by_contra! he
    rcases zero_pattern h u (by omega) with ⟨a,b,c,_⟩ | ⟨a,b,c,_⟩ <;> omega
  have hposD := hpos d (Or.inl hd)
  have hposR := hpos (right d) (Or.inr (Or.inl (by simpa using hd)))
  have hposU := hpos (up d) (Or.inr (Or.inr (by simpa using hd)))
  let g (u : Cell x y) : ℕ := (if u = d then 1 else 0) +
    (if u = right d then 1 else 0) + (if u = up d then 1 else 0)
  have hdr := right_ne hx d
  have hdu := up_ne hy d
  have hru := right_ne_up hx d
  have gl (u) : g u ≤ cost r q u := by
    by_cases h₀ : u = d
    · simpa [g, h₀, hdr.symm, hdu.symm] using (show 1 ≤ cost r q d by omega)
    by_cases h₁ : u = right d
    · simpa [g, h₁, hdr, hru] using (show 1 ≤ cost r q (right d) by omega)
    by_cases h₂ : u = up d
    · simpa [g, h₂, hdu, hru.symm] using (show 1 ≤ cost r q (up d) by omega)
    simp [g,h₀,h₁,h₂]
  have sg : ∑ u, g u = 3 := by simp [g, Finset.sum_add_distrib]
  have sc := sum_cost r q h
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun u _ => Nat.sub_add_cancel (gl u))
  rw [Finset.sum_add_distrib] at he
  change (∑ u, (cost r q u - g u)) + (∑ u, g u) = (∑ u, cost r q u) at he
  rw [sg] at he
  rw [htq] at sc
  have hz : ∑ u, (cost r q u - g u) = 0 := by omega
  have heq (u) : cost r q u = g u := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz u (Finset.mem_univ _)
    have := gl u
    omega
  have only (a : Cell x y) (ha : r a = 2) : a = d := by
    have ex : a = d ∨ a = right d ∨ a = up d := by
      by_contra! hn
      have hp := hpos a (Or.inl ha)
      simp [heq, g,hn.1,hn.2.1,hn.2.2] at hp
    have diag : g (right (up d)) = 0 := by
      rcases d with ⟨i,j⟩
      simp [g, right, up, Prod.mk.injEq]
    rcases ex with h₀|h₁|h₂
    · exact h₀
    · subst a
      have hc := hpos (right (up d)) (Or.inr (Or.inr (by simpa [right, up, down] using ha)))
      rw [heq,diag] at hc
      omega
    · subst a
      have hc := hpos (right (up d)) (Or.inr (Or.inl (by simpa using ha)))
      rw [heq,diag] at hc
      omega
  have unique (a b : Cell x y) (hab : a ≠ b) : ¬(r a = 2 ∧ r b = 2) :=
    fun h₂ => hab ((only a h₂.1).trans (only b h₂.2).symm)
  have allLocal (u) : (r u = 0 ∧ r (left u) = 0 ∧ r (down u) = 0 ∧ q u = 0) ∨
      (0 < r u ∧ 0 < r (left u) ∧ 0 < r (down u) ∧ q u = 1) := by
    by_cases hzero : cost r q u = 0
    · rcases zero_pattern h u hzero with h₀ | ⟨a,b,c,e⟩
      · exact Or.inl h₀
      · right; omega
    have hex : u = d ∨ u = right d ∨ u = up d := by
      by_contra! hn
      simp [heq, g,hn.1,hn.2.1,hn.2.2] at hzero
    have hcost : cost r q u = 1 := by
      rcases hex with rfl|rfl|rfl <;> simp [heq,g,hdr,hdr.symm,hdu,hdu.symm,hru,hru.symm]
    have hdouble : r u = 2 ∨ r (left u) = 2 ∨ r (down u) = 2 := by
      rcases hex with rfl|rfl|rfl <;> simp [hd]
    have noneAB := unique u (left u) (by rcases u with ⟨i,j⟩; simp [left,eq_sub_iff_add_eq])
    have noneAC := unique u (down u) (by rcases u with ⟨i,j⟩; simp [down,eq_sub_iff_add_eq])
    have noneBC := unique (left u) (down u) (by simp [left, down, Prod.mk.injEq])
    have he := h.cost_add u
    unfold incident at he
    have := h.black u
    have := h.white u
    have := h.white (left u)
    have := h.white (down u)
    right
    omega
  have closed (u) (hu : 0 < r u) : 0 < r (left u) ∧ 0 < r (down u) := by
    rcases allLocal u with ⟨a,_⟩|⟨_,b,c,_⟩ <;> omega
  have hall := full_of_predecessors (fun u => 0 < r u) closed (a := d) (by omega)
  refine ⟨?_,heq⟩
  constructor
  · intro u hu
    have := hall u
    have := h.white u
    have he : r u ≠ 2 := fun he => hu (only u he)
    omega
  · intro u
    have := hall u
    rcases allLocal u with ⟨a,_⟩|⟨_,_,_,b⟩ <;> omega

/-- Complete incoming-diagonal classification. In order, these are the physical
generators, the unique black H⁰ exception, and the unique doubled white. -/
theorem degree_one (hx : 2 ≤ x) (hy : 2 ≤ y) (r q : Cell x y → ℕ) (h : Admissible r q)
    (htq : ∑ u, r u = (∑ u, q u) + 1) :
    (∃ d, r d = 1 ∧ (∀ u ≠ d, r u = 0) ∧ ∀ u, q u = 0) ∨
    (∃ d, (∀ u, r u = 1) ∧ q d = 0 ∧ ∀ u ≠ d, q u = 1) ∨
    (∃ d, r d = 2 ∧ (∀ u ≠ d, r u = 1) ∧ ∀ u, q u = 1) := by
  by_cases hd : ∃ d, r d = 2
  · obtain ⟨d,hd⟩ := hd
    exact Or.inr (Or.inr ⟨d,hd,(single_double hx hy r q h htq d hd).1⟩)
  · push Not at hd
    have hle (u) : r u ≤ 1 := by have := hd u; have := h.white u; omega
    exact (no_double hx hy r q h hle htq).imp_right Or.inl

/-- Conversely, every one of the three labelled incoming patterns has total
degree −1. The proof counts the exceptional site in the ordinary natural sums. -/
theorem degree_one_iff (hx : 2 ≤ x) (hy : 2 ≤ y) (r q : Cell x y → ℕ) (h : Admissible r q) :
    (∑ u, r u) = (∑ u, q u) + 1 ↔
    (∃ d, r d = 1 ∧ (∀ u ≠ d, r u = 0) ∧ ∀ u, q u = 0) ∨
    (∃ d, (∀ u, r u = 1) ∧ q d = 0 ∧ ∀ u ≠ d, q u = 1) ∨
    (∃ d, r d = 2 ∧ (∀ u ≠ d, r u = 1) ∧ ∀ u, q u = 1) := by
  classical
  refine ⟨degree_one hx hy r q h,?_⟩
  intro hp
  obtain ⟨d,hd⟩ : ∃ d, ∀ u, r u = q u + if u = d then 1 else 0 := by
    rcases hp with ⟨d,hr,hn,hq⟩|⟨d,hr,hq,hn⟩|⟨d,hr,hn,hq⟩
    · refine ⟨d,fun u => ?_⟩
      by_cases hu : u = d
      · subst u
        simp [hr,hq]
      · simp [hu, hn u hu, hq]
    · refine ⟨d,fun u => ?_⟩
      by_cases hu : u = d
      · subst u
        simp [hr,hq]
      · simp [hu, hr, hn u hu]
    · refine ⟨d,fun u => ?_⟩
      by_cases hu : u = d
      · subst u
        simp [hr,hq]
      · simp [hu, hn u hu, hq]
  simp_rw [hd]
  simp [Finset.sum_add_distrib]

/-- Numerical positions (t,q) of the zero diagonal on the rectangular torus. -/
theorem positions_zero (r q : Cell x y → ℕ) (h : Admissible r q) (ht : ∑ u, r u = ∑ u, q u) :
    ((∑ u, r u) = 0 ∧ (∑ u, q u) = 0) ∨
    ((∑ u, r u) = x*y ∧ (∑ u, q u) = x*y) := by
  rcases degree_zero r q h ht with h0|h1
  · left
    simp [fun u => (h0 u).1, fun u => (h0 u).2]
  · right
    simp [fun u => (h1 u).1, fun u => (h1 u).2, Fintype.card_prod, ZMod.card]

/-- Numerical positions (t,q) of all potential sources mapping into the
physical cokernel. Which of the rows survive d₁ is a separate calculation. -/
theorem positions_one (hx : 2 ≤ x) (hy : 2 ≤ y) (r q : Cell x y → ℕ) (h : Admissible r q)
    (htq : ∑ u, r u = (∑ u, q u) + 1) :
    ((∑ u, r u) = 1 ∧ (∑ u, q u) = 0) ∨
    ((∑ u, r u) = x*y ∧ (∑ u, q u) = x*y-1) ∨
    ((∑ u, r u) = x*y+1 ∧ (∑ u, q u) = x*y) := by
  rcases degree_one hx hy r q h htq with ⟨_,_,_,hq⟩|⟨_,hr,_,_⟩|⟨_,_,_,hq⟩
  · left
    simp [hq] at htq ⊢
    exact htq
  · right; left
    have H : ∑ u, r u = x*y := by simp [hr, Fintype.card_prod,ZMod.card]
    omega
  · right; right
    have H : ∑ u, q u = x*y := by simp [hq, Fintype.card_prod,ZMod.card]
    omega

end Baxter.XYZ.KoszulIncidence
