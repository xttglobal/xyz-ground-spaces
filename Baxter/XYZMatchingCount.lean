/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZMatchingGeometry

noncomputable section
namespace Baxter.XYZ
namespace Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y]

/-- Select the edges carrying the distinguished colour zero. -/
def matchingOf (c : Colouring x y) : Matching x y :=
  ⟨Finset.univ.filter (fun e => c.val e = 0), fun v => by
    have hb : Function.Bijective (fun d => c.val (honeycombFace v d)) :=
      ⟨c.property v, Finite.surjective_of_injective (c.property v)⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hb.existsUnique 0⟩

abbrev Fibre (M : Matching x y) := {c : Colouring x y // matchingOf c = M}

theorem zero_iff {M : Matching x y} (c : Fibre M) (e : Edge x y) :
    c.val.val e = 0 ↔ e ∈ M.val := by
  have h := congrArg (fun N : Matching x y => e ∈ N.val) c.property
  simpa [matchingOf] using Iff.of_eq h

private def tagged (a b j : Fin 3) : Fin 3 := if j=a then 0 else if j=b then 1 else 2

private theorem tagged_inj : ∀ a b, a ≠ b → Function.Injective (tagged a b) := by decide

section
variable [Fact (1 < x)] [Fact (1 < y)]

theorem fibre_inhabited (M : Matching x y) : Nonempty (Fibre M) := by
  classical
  obtain ⟨p,hp⟩ := companion M
  let picked (e : Edge x y) := e ∉ M.val ∧ whiteEnd e = p e.1
  have unique_pick (v : Cell x y × Bool) : ∃! j, picked (honeycombFace v j) := by
    rcases v with ⟨u,s⟩
    cases s
    · obtain ⟨d,hd,he⟩ := hp u
      exact ⟨d,⟨hd,he⟩, fun j hj => whiteEnd_injective u (hj.2.trans he.symm)⟩
    · obtain ⟨d,hd,he⟩ := (residual_white_iff M (p.symm u) u).mp
        (by simpa using hp (p.symm u))
      have hpd : p (blackAt u d) = u := by rw [he, p.apply_symm_apply]
      refine ⟨d,⟨hd,(white_inverse u d).trans hpd.symm⟩,fun j hj => ?_⟩
      apply blackAt_injective u
      apply p.injective
      exact hj.2.symm.trans ((white_inverse u j).trans hpd.symm)
  let c (e : Edge x y) : Fin 3 := if e ∈ M.val then 0 else if picked e then 1 else 2
  have hc : Proper c := by
    intro v
    obtain ⟨a,ha,hua⟩ := M.property v
    obtain ⟨b,hb,hub⟩ := unique_pick v
    have hab : a ≠ b := fun he => hb.1 (he ▸ ha)
    have e (j) : c (honeycombFace v j) = tagged a b j := by
      have hm : honeycombFace v j ∈ M.val ↔ j=a := ⟨hua j,fun h => h ▸ ha⟩
      have hp' : picked (honeycombFace v j) ↔ j=b := ⟨hub j,fun h => h ▸ hb⟩
      simp [c,tagged,hm,hp']
    exact fun i j h => tagged_inj a b hab ((e i).symm.trans (h.trans (e j)))
  refine ⟨⟨⟨c,hc⟩,Subtype.ext ?_⟩⟩
  ext e
  simp only [matchingOf, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hm : e ∈ M.val <;> by_cases hp : picked e <;> simp [c,hm,hp]

/-- The arbitrary choice of one alternating colouring on each residual cycle
only supplies an origin for the binary choices. -/
def reference (M : Matching x y) : Fibre M := Classical.choice (fibre_inhabited M)

end

omit [NeZero x] [NeZero y] in
private theorem component_on_face (M : Matching x y) (v : Cell x y × Bool) (j : Fin 3)
    (he : honeycombFace v j ∉ M.val) :
    (complementGraph M).connectedComponentMk ((honeycombFace v j).1,false) =
      (complementGraph M).connectedComponentMk v := by
  rcases v with ⟨v,s⟩
  cases s
  · rfl
  · apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    exact ⟨_, he, Or.inl ⟨rfl, Prod.ext (white_inverse v j).symm rfl⟩⟩

private def turn (s : Bool) : Equiv.Perm (Fin 3) :=
  if s then Equiv.swap 1 2 else Equiv.refl _

private theorem turn_zero (s : Bool) : turn s 0 = 0 := by cases s <;> rfl
private theorem turn_one_inj : Function.Injective (fun s => turn s 1) := by decide
private theorem turn_inj_at : ∀ i : Fin 3, i ≠ 0 → Function.Injective (fun s => turn s i) := by decide

private def applyChoices {M : Matching x y} (base : Fibre M) (bits : (complementGraph M).ConnectedComponent → Bool)
    (e : Edge x y) := turn (bits ((complementGraph M).connectedComponentMk (e.1,false))) (base.val.val e)

private theorem choices_on_face {M : Matching x y} (base : Fibre M)
    (bits : (complementGraph M).ConnectedComponent → Bool) (v : Cell x y × Bool) (d : Fin 3) :
    applyChoices base bits (honeycombFace v d) =
      turn (bits ((complementGraph M).connectedComponentMk v)) (base.val.val (honeycombFace v d)) := by
  unfold applyChoices
  by_cases h : honeycombFace v d ∈ M.val
  · rw [(zero_iff base _).mpr h,turn_zero,turn_zero]
  · rw [component_on_face M v d h]

private def colouringWith {M : Matching x y} (base : Fibre M) (bits : (complementGraph M).ConnectedComponent → Bool) :
    Fibre M := by
  let c := applyChoices base bits
  have proper : Proper c := by
    intro v i j h
    change applyChoices base bits (honeycombFace v i) = applyChoices base bits (honeycombFace v j) at h
    rw [choices_on_face, choices_on_face] at h
    exact base.val.property v ((turn _).injective h)
  refine ⟨⟨c,proper⟩,Subtype.ext ?_⟩
  ext e
  simp only [matchingOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← zero_iff base]
  let t := turn (bits ((complementGraph M).connectedComponentMk (e.1,false)))
  change t (base.val.val e) = 0 ↔ base.val.val e = 0
  exact ⟨fun h => t.injective (h.trans (turn_zero _).symm), fun h => by rw [h]; exact turn_zero _⟩

private def nodeBit (a b : Fin 3 → Fin 3) : Bool := decide (a ≠ b)

set_option maxHeartbeats 4000000 in
private theorem local_turn : ∀ (a b : Fin 3 → Fin 3), Function.Injective a → Function.Injective b →
    (∀ j, a j = 0 ↔ b j = 0) → ∀ j, turn (nodeBit a b) (a j) = b j := by decide

private def nodeChoice {M : Matching x y} (a b : Fibre M) (v : Cell x y × Bool) :=
  nodeBit (a.val.val ∘ honeycombFace v) (b.val.val ∘ honeycombFace v)

private theorem nodeChoice_spec {M : Matching x y} (a b : Fibre M) (v : Cell x y × Bool) (j : Fin 3) :
    turn (nodeChoice a b v) (a.val.val (honeycombFace v j)) = b.val.val (honeycombFace v j) :=
  local_turn _ _ (a.val.property v) (b.val.property v)
    (fun d => (zero_iff a (honeycombFace v d)).trans (zero_iff b _).symm) j

private theorem adjacentChoice {M : Matching x y} (a b : Fibre M) {v w : Cell x y × Bool}
    (h : (complementGraph M).Adj v w) : nodeChoice a b v = nodeChoice a b w := by
  obtain ⟨e,he,hends⟩ := h
  have hblack := nodeChoice_spec a b (e.1,false) e.2
  have hwhite := nodeChoice_spec a b (whiteEnd e,true) e.2
  rw [black_inverse] at hwhite
  have hval : a.val.val e ≠ 0 := fun hz => he ((zero_iff a _).mp hz)
  have H := turn_inj_at _ hval (hblack.trans hwhite.symm)
  rcases hends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact H
  · exact H.symm

private def cycleChoices {M : Matching x y} (a b : Fibre M) :
    (complementGraph M).ConnectedComponent → Bool :=
  Quot.lift (nodeChoice a b) fun _ _ hr => by
    obtain ⟨w⟩ := hr
    induction w with
    | nil => rfl
    | cons he _ ih => exact (adjacentChoice a b he).trans ih

/-- Colourings with colour-zero matching M are in bijection with binary choices,
one per connected component of the graph obtained by deleting M. -/
def fibreEquiv [Fact (1 < x)] [Fact (1 < y)] (M : Matching x y) : ((complementGraph M).ConnectedComponent → Bool) ≃ Fibre M where
  toFun := colouringWith (reference M)
  invFun := cycleChoices (reference M)
  left_inv bits := by
    funext C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      let a := reference M
      obtain ⟨j,hj⟩ := Finite.surjective_of_injective (a.val.property v) 1
      apply turn_one_inj
      have h := nodeChoice_spec a (colouringWith a bits) v j
      have e := choices_on_face a bits v j
      change turn (nodeChoice a (colouringWith a bits) v) (a.val.val (honeycombFace v j)) = applyChoices a bits (honeycombFace v j) at h
      change a.val.val (honeycombFace v j) = 1 at hj
      rw [e, hj] at h
      exact h
  right_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    funext e
    change turn (nodeChoice (reference M) b (e.1,false)) ((reference M).val.val e) = b.val.val e
    exact nodeChoice_spec (reference M) b (e.1,false) e.2

end Honeycomb

open scoped Classical

/-- The labelled honeycomb edge-colouring count of Theorem 1. -/
theorem honeycomb_matching_identity (x y : ℕ) [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y) :
    Nat.card (Colouring x y) = ∑ M : Matching x y, 2 ^ cycleCount M := by
  classical
  letI : Fact (1 < x) := ⟨hx⟩
  letI : Fact (1 < y) := ⟨hy⟩
  let f : Colouring x y → Matching x y := Honeycomb.matchingOf
  calc
    _ = Nat.card (Σ M : Matching x y, {c : Colouring x y // f c = M}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ M : Matching x y, Nat.card (Honeycomb.Fibre M) := Nat.card_sigma
    _ = _ := by
      apply Finset.sum_congr rfl
      intro M _
      rw [← Nat.card_congr (Honeycomb.fibreEquiv M)]
      simp [cycleCount]

end Baxter.XYZ
