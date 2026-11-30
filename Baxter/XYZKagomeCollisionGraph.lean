/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeJacobian

/-! Universal elimination of the matching and complementary-edge equations
at a collision. Test rings may have nilpotent elements. -/
noncomputable section
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y]

abbrev Cycle (M : Matching x y) := (complementGraph M).ConnectedComponent

/-- At a complementary edge, its common colour fixes the sign on both local
triangle parameters. At a matching edge the two incident squares agree. -/
def NodeParameters (M : Matching x y) (R : Type*) [CommRing R] :=
  {t : Cell x y × Bool → R // ∀ e : Edge x y,
    (e ∉ M.val → t (e.1,false) = t (whiteEnd e,true)) ∧
    (e ∈ M.val → t (e.1,false)^2 = t (whiteEnd e,true)^2)}

def CycleParameters (M : Matching x y) (R : Type*) [CommRing R] :=
  {f : Cycle M → R // ∀ i j, f i ^ 2 = f j ^ 2}

variable {M : Matching x y} {R S : Type*} [CommRing R] [CommRing S]

omit [NeZero x] [NeZero y] in
private theorem residual_agrees (t : NodeParameters M R) {v w : Cell x y × Bool}
    (h : (complementGraph M).Adj v w) : t.val v = t.val w := by
  rcases h with ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (t.property e).1 he
  · exact ((t.property e).1 he).symm

private def cycleValue (t : NodeParameters M R) : Cycle M → R :=
  Quot.lift t.val fun _ _ h => by
    obtain ⟨w⟩ := h
    induction w with
    | nil => rfl
    | cons he _ ih => exact (residual_agrees t he).trans ih

private theorem squares_constant (t : NodeParameters M R) (v : Cell x y × Bool) :
    t.val v ^ 2 = t.val ((0,0),true)^2 := by
  classical
  have edge (e : Edge x y) : t.val (e.1,false)^2 = t.val (whiteEnd e,true)^2 := by
    by_cases he : e ∈ M.val
    · exact (t.property e).2 he
    · exact congrArg (· ^ 2) ((t.property e).1 he)
  have white := white_assignment_constant_of_neighbours (fun u => t.val (u,true)^2)
    (fun u => ⟨(edge (u,0)).symm.trans (edge (u,1)),(edge (u,1)).symm.trans (edge (u,2))⟩)
  rcases v with ⟨u,_|_⟩
  · exact (edge (u,0)).trans (white _)
  · exact white u

/-- Functor-of-points equivalence for the local equations of the graph.
It gives one independent parameter for each residual cycle and the equality
of all its squares, over every commutative test ring. -/
def collisionParameters (M : Matching x y) (R : Type*) [CommRing R] :
    NodeParameters M R ≃ CycleParameters M R where
  toFun t := ⟨cycleValue t, by
    intro i j
    induction i using Quot.ind with | _ v =>
      induction j using Quot.ind with | _ w =>
        exact (squares_constant t v).trans (squares_constant t w).symm⟩
  invFun f := ⟨fun v => f.val ((complementGraph M).connectedComponentMk v),by
    intro e
    constructor
    · intro he
      apply congrArg f.val
      apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      exact ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
    · intro _
      exact f.property _ _⟩
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext i
    induction i using Quot.ind with | _ v => rfl

def mapNodeParameters (φ : R →+* S) (t : NodeParameters M R) : NodeParameters M S :=
  ⟨φ ∘ t.val,fun e => ⟨fun he => congrArg φ ((t.property e).1 he),fun he => by
    simp only [Function.comp_apply,←map_pow]
    exact congrArg φ ((t.property e).2 he)⟩⟩

def mapCycleParameters (φ : R →+* S) (f : CycleParameters M R) : CycleParameters M S :=
  ⟨φ ∘ f.val,fun i j => by simpa only [Function.comp_apply,←map_pow] using congrArg φ (f.property i j)⟩

theorem collisionParameters_natural (φ : R →+* S) (t : NodeParameters M R) :
    collisionParameters M S (mapNodeParameters φ t) = mapCycleParameters φ (collisionParameters M R t) := by
  apply Subtype.ext
  funext i
  induction i using Quot.ind with | _ v => rfl

end Baxter.XYZ.Collision
