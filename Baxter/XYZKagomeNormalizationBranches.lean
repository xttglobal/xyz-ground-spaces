/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationComponents
import Baxter.XYZKagomeNormalization

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y]

theorem mem_colourClass (c : Colouring x y) (d : Fin 3) (e : Edge x y) :
    e ∈ (colourClass c d).val ↔ c.val e = d := by
  change e ∈ Finset.univ.filter (fun e => Equiv.swap d 0 (c.val e) = 0) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← (Equiv.swap d 0).apply_eq_iff_eq]
  simp

abbrev Incidence (M : Matching x y) :=
  {ca : Pinned x y × Fin 3 // colourClass ca.1.val ca.2 = M}

variable [Fact (1 < x)] [Fact (1 < y)]

def originPerm (M : Matching x y) : Equiv.Perm (Fin 3) := ((pinColours x y) (reference M).val).2
def anchor (M : Matching x y) := (complementGraph M).connectedComponentMk (0,false)

private abbrev AnchoredFibre (M : Matching x y) := {c : Fibre M // ∀ j : Fin 3,
  c.val.val (honeycombFace (0,false) j) = originPerm M j}

private def basedEquiv (M : Matching x y) :
    {bits : (complementGraph M).ConnectedComponent → Bool // bits (anchor M) = false} ≃ AnchoredFibre M :=
  (fibreEquiv M).subtypeEquiv fun bits => by
    constructor
    · intro h j
      change ((if bits (anchor M) then Equiv.swap 1 2 else Equiv.refl _) (originPerm M j)) = originPerm M j
      rw [h]; rfl
    · intro h
      have hj := h ((originPerm M).symm 1)
      change ((if bits (anchor M) then Equiv.swap 1 2 else Equiv.refl _) (originPerm M ((originPerm M).symm 1))) =
        originPerm M ((originPerm M).symm 1) at hj
      rw [Equiv.apply_symm_apply] at hj
      cases he : bits (anchor M) <;> simp_all

private theorem incidence_direction {M : Matching x y} (p : Incidence M) :
    originPerm M p.val.2 = 0 := by
  let e : Edge x y := honeycombFace (0,false) p.val.2
  have he : e ∈ (colourClass p.val.1.val p.val.2).val :=
    (mem_colourClass _ _ _).mpr (p.val.1.property _)
  rw [p.property] at he
  exact (zero_iff (reference M) e).mpr he

private def incidenceEquiv (M : Matching x y) : AnchoredFibre M ≃ Incidence M where
  toFun t := by
    let P := originPerm M
    let c : Pinned x y := ⟨relabel P.symm t.val.val,fun j => by
      change P.symm (t.val.val.val (honeycombFace (0,false) j)) = j
      rw [t.property]; exact P.symm_apply_apply _⟩
    refine ⟨(c,P.symm 0),Subtype.ext ?_⟩
    ext e
    rw [mem_colourClass,← zero_iff t.val]
    exact P.symm.injective.eq_iff
  invFun p := by
    let P := originPerm M
    let c := relabel P p.val.1.val
    have hm : matchingOf c = M := by
      apply Subtype.ext
      ext e
      change e ∈ Finset.univ.filter (fun e => P (p.val.1.val.val e) = 0) ↔ _
      simp only [Finset.mem_filter, Finset.mem_univ,true_and]
      have he := Iff.of_eq (congrArg (fun N : Matching x y => e ∈ N.val) p.property)
      refine Iff.trans ?_ he
      rw [mem_colourClass]
      exact (show P (p.val.1.val.val e) = 0 ↔ _ by
        rw [← incidence_direction p]; exact P.injective.eq_iff)
    refine ⟨⟨c,hm⟩, fun j => ?_⟩
    change P (p.val.1.val.val (honeycombFace (0,false) j)) = P j
    rw [p.val.1.property]
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext e
    exact (originPerm M).apply_symm_apply _
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext e
      exact (originPerm M).symm_apply_apply _
    · exact ((originPerm M).symm_apply_eq).mpr (incidence_direction p).symm

private def excludeAnchor {α : Type*} (a : α) :
    ({i : α // i ≠ a} → Bool) ≃ {f : α → Bool // f a = false} where
  toFun g := ⟨fun i => if h : i=a then false else g ⟨i,h⟩,by simp⟩
  invFun f i := f.val i.val
  left_inv g := by funext i; simp [i.property]
  right_inv f := by
    apply Subtype.ext
    funext i
    change (if h : i=a then false else f.val i) = f.val i
    by_cases hi : i=a
    · subst i; simp [f.property]
    · simp [hi]

/-- Index the cycles other than the one containing the base black cell. -/
def cycleIndex (M : Matching x y) :
    {C : (complementGraph M).ConnectedComponent // C ≠ anchor M} ≃ Fin (cycleCount M-1) := by
  let C := (complementGraph M).ConnectedComponent
  letI := Fintype.ofFinite C
  apply Finite.equivFinOfCardEq
  change Nat.card {i : C // ¬i=anchor M} = Nat.card C-1
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]

def cycleBit (M : Matching x y) (b : Collision.Mask (cycleCount M-1))
    (c : (complementGraph M).ConnectedComponent) := if h : c=anchor M then false else b (cycleIndex M ⟨c,h⟩)

/-- Branch signs select the pinned normalization component above the specified
matching. The cycle at the base vertex fixes the common sign of the local parameter. -/
def branchEquiv (M : Matching x y) : Collision.Mask (cycleCount M-1) ≃ Incidence M :=
  ((Equiv.arrowCongr (cycleIndex M).symm (Equiv.refl Bool)).trans
    (excludeAnchor (anchor M))).trans ((basedEquiv M).trans (incidenceEquiv M))

theorem branch_colour (M : Matching x y) (b : Collision.Mask (cycleCount M-1)) (e : Edge x y) :
    (branchEquiv M b).val.1.val.val e = (originPerm M).symm
      ((if cycleBit M b ((complementGraph M).connectedComponentMk (e.1,false))
        then Equiv.swap 1 2 else Equiv.refl _) ((reference M).val.val e)) := rfl

theorem branch_singleton (M : Matching x y) (b : Collision.Mask (cycleCount M-1)) :
    (branchEquiv M b).val.2 = (originPerm M).symm 0 := rfl

/-- Incidences across all matchings are precisely the three marked singleton
classes on each pinned component. -/
def branchLabels (x y : ℕ) [NeZero x] [NeZero y] [Fact (1 < x)] [Fact (1 < y)] :
    (Σ M : Matching x y, Collision.Mask (cycleCount M-1)) ≃ (Pinned x y × Fin 3) :=
  (Equiv.sigmaCongrRight branchEquiv).trans
    (Equiv.sigmaFiberEquiv (fun p : Pinned x y × Fin 3 => colourClass p.1.val p.2))

end Baxter.XYZ.Honeycomb
