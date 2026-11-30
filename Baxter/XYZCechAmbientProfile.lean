/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechHoneycombCut

/-! Ordinary Čech support for the joint Koszul resolution of the black and
white trilinear equations in the spin-projective ambient space. -/
namespace Baxter.XYZ.Cech

open KoszulIncidence

variable {x y : ℕ} [NeZero x] [NeZero y]

/-- Each face has two physical equations, hence its exterior degree is 0, 1 or 2. -/
abbrev Occupation (x y : ℕ) := Cell x y → Fin 3

def edgeLoad (B W : Occupation x y) (e : Edge x y) : ℕ :=
  (B e.1).val + (W (whiteEnd e)).val

def exteriorDegree (B W : Occupation x y) : ℕ :=
  (∑ u, (B u).val) + (∑ u, (W u).val)

def harmonicDegree (B W : Occupation x y) : ℕ :=
  ∑ e, if 3 ≤ edgeLoad B W e then 1 else 0

def defect (n : ℕ) : ℕ := if n = 1 ∨ n = 4 then 1 else 0

def totalDefect (B W : Occupation x y) : ℕ := ∑ e, defect (edgeLoad B W e)

/-- At load 2 the edge twist is −1 and its ordinary Čech cohomology vanishes. -/
def ambientAdmissible (B W : Occupation x y) : Prop := ∀ e, edgeLoad B W e ≠ 2

private theorem load_rule (a b : Fin 3) (h : a.val + b.val ≠ 2) :
    a.val + b.val = 3 * (if 3 ≤ a.val + b.val then 1 else 0) + defect (a.val+b.val) := by
  revert a b
  decide

theorem sum_edgeLoad (B W : Occupation x y) :
    (∑ e, edgeLoad B W e) = 3 * exteriorDegree B W := by
  classical
  have perm (d : Fin 3) : (∑ u : Cell x y, (W (whiteEnd (u,d))).val) = ∑ u, (W u).val := by
    simp_rw [whiteEnd_eq_offset]
    exact Equiv.sum_comp (Equiv.addRight (offset d)) (fun u => (W u).val)
  rw [Fintype.sum_prod_type]
  simp only [edgeLoad,Finset.sum_add_distrib,Fin.sum_univ_three]
  rw [perm 0, perm 1, perm 2]
  unfold exteriorDegree
  omega

/-- The ambient total-degree deficit is one third of the number of defect
edges. This counts all 4xy exterior generators with their two incidences. -/
theorem ambient_degree_identity (B W : Occupation x y) (h : ambientAdmissible B W) :
    3 * exteriorDegree B W = 3 * harmonicDegree B W + totalDefect B W := by
  rw [← sum_edgeLoad]
  have rule (e) : edgeLoad B W e =
      3 * (if 3 ≤ edgeLoad B W e then 1 else 0) + defect (edgeLoad B W e) :=
    load_rule _ _ (h e)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,harmonicDegree,totalDefect] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => rule e)

theorem ambient_nonpositive (B W : Occupation x y) (h : ambientAdmissible B W) :
    harmonicDegree B W ≤ exteriorDegree B W := by
  have := ambient_degree_identity B W h
  omega

theorem ambient_incoming (B W : Occupation x y) (h : ambientAdmissible B W) :
    exteriorDegree B W = harmonicDegree B W + 1 ↔ totalDefect B W = 3 := by
  have := ambient_degree_identity B W h
  omega

/-- Height labels on the two sides are opposite mod 3. Equality selects
exactly the edges with zero deficit in a surviving box. -/
private theorem defect_eq_height (a b : Fin 3) (h : a.val+b.val ≠ 2) :
    defect (a.val+b.val) = if a = -b then 0 else 1 := by
  revert a b
  decide

/-- Uniform pairs (0,0), (2,1) and (1,2) are exactly the zero diagonal. -/
theorem ambient_degree_zero (B W : Occupation x y) (h : ambientAdmissible B W) :
    exteriorDegree B W = harmonicDegree B W ↔ ∃ k : Fin 3, (∀ u, B u = k) ∧ (∀ u, W u = -k) := by
  classical
  have H := ambient_degree_identity B W h
  constructor
  · intro he
    have hd : ∑ e, defect (edgeLoad B W e) = 0 := by change totalDefect B W = 0; omega
    have allE (u : Cell x y) (d : Fin 3) : B u = -W (whiteEnd (u,d)) := by
      have h₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hd
        (u,d) (Finset.mem_univ _)
      unfold edgeLoad at h₀
      rw [defect_eq_height _ _ (h (u,d))] at h₀
      simpa using h₀
    have center (u) : B u = -W u := allE u 0
    have Wclosed (u : Cell x y) (hu : W u = W 0) :
        W (left u) = W 0 ∧ W (down u) = W 0 := by
      have hl : B u = -W (left u) := allE u 1
      have hd' : B u = -W (down u) := allE u 2
      exact ⟨(neg_inj.mp (hl.symm.trans (center u))).trans hu,
             (neg_inj.mp (hd'.symm.trans (center u))).trans hu⟩
    have hw := full_of_predecessors (fun u => W u = W 0) Wclosed (a := 0) rfl
    exact ⟨-W 0,fun u => (center u).trans (congrArg Neg.neg (hw u)),by simpa using hw⟩
  · rintro ⟨k,hB,hW⟩
    have hd : totalDefect B W = 0 := by
      unfold totalDefect
      apply Finset.sum_eq_zero
      intro e _
      exact (defect_eq_height _ _ (h e)).trans (by simp [hB,hW])
    omega

/-- Cells of black height k and white height k (with the white sign convention). -/
def heightClass (r : Occupation x y) (k : Fin 3) := Finset.univ.filter (fun u => r u = k)

@[simp] theorem mem_heightClass (r : Occupation x y) (k : Fin 3) (u : Cell x y) :
    u ∈ heightClass r k ↔ r u = k := by simp [heightClass]

/-- Every edge crossing a height class contributes one defect. -/
theorem height_boundary_le (B W : Occupation x y) (h : ambientAdmissible B W) (k : Fin 3) :
    boundarySize (heightClass B k) (heightClass W (-k)) ≤ totalDefect B W := by
  classical
  let O (d : Fin 3) (u : Cell x y) := B u = k ∧ W (whiteEnd (u,d)) ≠ -k
  let I (d : Fin 3) (u : Cell x y) := W (whiteEnd (u,d)) = -k ∧ B u ≠ k
  have hO (d) : outgoing (heightClass B k) (heightClass W (-k)) d = Finset.univ.filter (O d) := by
    ext u
    simp [outgoing,O,whiteEnd_eq_offset]
  have hI (d) : incoming (heightClass B k) (heightClass W (-k)) d = Finset.univ.filter (I d) := by
    ext u
    simp [incoming,I,whiteEnd_eq_offset]
  simp only [boundarySize,hO,hI,Finset.card_filter,totalDefect]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro d _
  rw [edgeLoad,defect_eq_height _ _ (h (u,d))]
  by_cases hB : B u = k <;> by_cases hW : W (whiteEnd (u,d)) = -k
  · simp [O,I,hB,hW]
  · have hh : k ≠ -W (whiteEnd (u,d)) := by
      intro he
      exact hW (by rw [he,neg_neg])
    simp [O,I,hB,hW,hh]
  · simp [O,I,hB,hW]
  · simp [O,I,hB,hW]

/-- On total degree −1, all exterior occupations agree with one of the
three uniform profiles away from exactly one black or white site. -/
theorem ambient_minus_one (B W : Occupation x y) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : ambientAdmissible B W) (hd : exteriorDegree B W = harmonicDegree B W + 1) :
    ∃ k : Fin 3,
      (∃ u, B u ≠ k ∧ (∀ v ≠ u, B v = k) ∧ ∀ v, W v = -k) ∨
      (∃ u, W u ≠ -k ∧ (∀ v ≠ u, W v = -k) ∧ ∀ v, B v = k) := by
  classical
  have hn : Fintype.card (Fin 3) < Fintype.card (Cell x y) := by
    simp only [Fintype.card_fin,Fintype.card_prod,ZMod.card]
    nlinarith
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt B hn
  let k := B a
  let U := heightClass B k
  let V := heightClass W (-k)
  have hU : 1 < U.card := by
    by_contra! hn
    exact hab (Finset.card_le_one.mp hn a ((mem_heightClass ..).mpr rfl)
      b ((mem_heightClass ..).mpr he.symm))
  have hc := classify_three_cut hx hy U V (le_trans (height_boundary_le B W h k)
    ((ambient_incoming B W h).mp hd).le)
  have hs : Uᶜ.card + Vᶜ.card ≤ 1 := hc.resolve_left (by omega)
  have fail : ¬ ((∀ u, B u = k) ∧ ∀ u, W u = -k) := by
    intro hh
    have := (ambient_degree_zero B W h).mpr ⟨k,hh⟩
    omega
  have miss (r : Occupation x y) (t : Fin 3) (h₀ : (heightClass r t)ᶜ.card = 0) :
      ∀ v, r v = t := by
    intro v
    by_contra e
    have hm : v ∈ (heightClass r t)ᶜ := by simpa using e
    simp [Finset.card_eq_zero.mp h₀] at hm
  have uniqueM (r : Occupation x y) (t : Fin 3) (h₀ : (heightClass r t)ᶜ.card = 1) :
      ∃ u, r u ≠ t ∧ ∀ v ≠ u, r v = t := by
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h₀
    have hm : u ∈ (heightClass r t)ᶜ := by simp [hu]
    refine ⟨u,by simpa using hm,?_⟩
    intro v hv
    by_contra e
    have hm : v ∈ (heightClass r t)ᶜ := by simpa using e
    exact hv (Finset.mem_singleton.mp (hu ▸ hm))
  refine ⟨k,?_⟩
  by_cases h₀ : Uᶜ.card = 0
  · have h₁ : Vᶜ.card = 1 := by
      by_contra hn
      exact fail ⟨miss B k h₀,miss W (-k) (by change Vᶜ.card = 0; omega)⟩
    obtain ⟨u,hu,hv⟩ := uniqueM W (-k) h₁
    exact Or.inr ⟨u,hu,hv,miss B k h₀⟩
  · obtain ⟨u,hu,hv⟩ := uniqueM B k (by change Uᶜ.card = 1; omega)
    exact Or.inl ⟨u,hu,hv,miss W (-k) (by change Vᶜ.card = 0; omega)⟩

/-- The exceptional exterior degree is uniquely fixed by the twist −1
exclusion. The successor is taken in Fin 3, so the last case is 2 to 0. -/
private theorem unique_exception (a s : Fin 3) (h : a ≠ s) (ha : a.val + (-s).val ≠ 2) :
    a = s+1 := by
  revert a s
  decide

theorem ambient_minus_one_labels (B W : Occupation x y) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : ambientAdmissible B W) (hd : exteriorDegree B W = harmonicDegree B W + 1) :
    ∃ s : Fin 3,
      (∃ u, B u = s+1 ∧ (∀ v ≠ u, B v = s) ∧ ∀ v, W v = -s) ∨
      (∃ u, W u = -s+1 ∧ (∀ v ≠ u, W v = -s) ∧ ∀ v, B v = s) := by
  obtain ⟨s,⟨u,hu,ho,hw⟩ | ⟨u,hu,ho,hb⟩⟩ := ambient_minus_one B W hx hy h hd
  · refine ⟨s,Or.inl ⟨u,unique_exception _ _ hu ?_, ho,hw⟩⟩
    have he := h (u,0)
    simpa [edgeLoad,hw] using he
  · refine ⟨s,Or.inr ⟨u,unique_exception _ _ hu ?_,ho,hb⟩⟩
    have he := h (u,0)
    change (B u).val + (W u).val ≠ 2 at he
    simpa [hb,add_comm] using he

theorem sum_one_exception (r : Occupation x y) (u : Cell x y) (k : Fin 3)
    (ho : ∀ v ≠ u, r v = k) : (∑ v, (r v).val) + k.val =
        (x*y)*k.val + (r u).val := by
  classical
  have hr (v : Cell x y) : (r v).val + (if v = u then k.val else 0) =
      k.val + (if v = u then (r u).val else 0) := by
    by_cases hv : v=u <;> simp [hv,ho,add_comm]
  simpa [Finset.sum_add_distrib,Fintype.card_prod,ZMod.card] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hr v)

theorem occupation_values : ∀ s : Fin 3,
    (s.val = 0 ∧ (-s).val = 0 ∧ (s+1).val = 1 ∧ (-s+1).val = 1) ∨
    (s.val = 1 ∧ (-s).val = 2 ∧ (s+1).val = 2 ∧ (-s+1).val = 0) ∨
    (s.val = 2 ∧ (-s).val = 1 ∧ (s+1).val = 0 ∧ (-s+1).val = 2) := by decide

theorem ambient_incoming_positions (B W : Occupation x y) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : ambientAdmissible B W) (hd : exteriorDegree B W = harmonicDegree B W + 1) :
    exteriorDegree B W = 1 ∨ exteriorDegree B W = 3*(x*y)+1 ∨ exteriorDegree B W + 2 = 3*(x*y) := by
  obtain ⟨s,⟨u,hu,ho,hw⟩ | ⟨u,hu,ho,hb⟩⟩ := ambient_minus_one_labels B W hx hy h hd
  · have H := sum_one_exception B u s ho
    rw [hu] at H
    simp only [exteriorDegree,hw,Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card,
      nsmul_eq_mul]
    rcases occupation_values s with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;>
      simp_all <;> omega
  · have H := sum_one_exception W u (-s) ho
    rw [hu] at H
    simp only [exteriorDegree,hb,Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card,
      nsmul_eq_mul]
    rcases occupation_values s with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;>
      simp_all <;> omega

end Baxter.XYZ.Cech
