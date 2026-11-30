/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPadding
import Baxter.XYZColourSectors

noncomputable section
namespace Baxter.XYZ.Honeycomb

/-- Nonzero increments in the Klein four-group, in the order in which
the cyclic height word 0,1,2 crosses the three physical edge colours. -/
def heightShift (a : Fin 4) (d : Fin 3) : Fin 4 :=
  ![![1,3,2],![0,2,3],![3,1,0],![2,0,1]] a d

def heightEdge (a b : Fin 4) : Fin 3 :=
  if heightShift a 0=b then 0 else if heightShift a 1=b then 1 else 2

theorem height_edge_shift : ∀ (a : Fin 4) (d : Fin 3),heightEdge a (heightShift a d)=d := by decide

private theorem height_square : ∀ (a : Fin 4) (u b v d f : Fin 3),
    Function.Injective ![f,b,u] → Function.Injective ![f,d,v] →
      heightShift (heightShift a u) d=heightShift (heightShift a b) v ∧
      heightEdge (heightShift a u) (heightShift a b)=f := by decide

private theorem height_triangle_rule : ∀ a b c d : Fin 4,
    Function.Injective ![a,b,c] → Function.Injective ![d,b,c] →
      Function.Injective ![heightEdge b c,heightEdge a c,heightEdge a b] ∧
      Function.Injective ![heightEdge b c,heightEdge b d,heightEdge c d] := by decide

/-- A periodic proper colouring of the dual triangular lattice gives
a labelled honeycomb colouring by taking the three differences
of its local height values. -/
def heightColouring {x y : ℕ} (F : Cell x y → Fin 4) (h : properHeights F) : Colouring x y := by
  let f (e : Edge x y) := ![heightEdge (F (e.1.1+1,e.1.2)) (F (e.1.1,e.1.2+1)),
    heightEdge (F e.1) (F (e.1.1,e.1.2+1)),heightEdge (F e.1) (F (e.1.1+1,e.1.2))] e.2
  refine ⟨f,?_⟩
  rintro ⟨⟨i,j⟩,b⟩
  have H := height_triangle_rule _ _ _ _ (h i j).1 (h i j).2
  cases b
  · convert H.1 using 1
    funext d; fin_cases d <;> rfl
  · convert H.2 using 1
    funext d; fin_cases d <;> rfl

theorem heightColouring_inj_fixed {x y : ℕ} [NeZero x] [NeZero y] (F G : Cell x y → Fin 4)
    (hF : properHeights F) (hG : properHeights G) (base : F (0,0)=G (0,0))
    (e : heightColouring F hF=heightColouring G hG) : F=G := by
  have inv : ∀ a b c : Fin 4,a≠b → a≠c → heightEdge a b=heightEdge a c → b=c := by decide
  have propagate (i : ZMod x) (j : ZMod y) (h : F (i,j)=G (i,j)) :
      F (i+1,j)=G (i+1,j) ∧ F (i,j+1)=G (i,j+1) := by
    have xF : F (i,j)≠F (i+1,j) := fun h => (by decide : (0:Fin 3)≠1) ((hF i j).1 (a₁:=0) (a₂:=1) h)
    have xG : G (i,j)≠G (i+1,j) := fun h => (by decide : (0:Fin 3)≠1) ((hG i j).1 (a₁:=0) (a₂:=1) h)
    have yF : F (i,j)≠F (i,j+1) := fun h => (by decide : (0:Fin 3)≠2) ((hF i j).1 (a₁:=0) (a₂:=2) h)
    have yG : G (i,j)≠G (i,j+1) := fun h => (by decide : (0:Fin 3)≠2) ((hG i j).1 (a₁:=0) (a₂:=2) h)
    constructor
    · apply inv _ _ _ (h ▸ xF) xG
      have H := congrArg (fun c : Colouring x y => c.val ((i,j),2)) e
      change heightEdge (F (i,j)) _ = heightEdge (G (i,j)) _ at H
      rwa [h] at H
    · apply inv _ _ _ (h ▸ yF) yG
      have H := congrArg (fun c : Colouring x y => c.val ((i,j),1)) e
      change heightEdge (F (i,j)) _ = heightEdge (G (i,j)) _ at H
      rwa [h] at H
  have h₀ (i : ℕ) : F (i,0)=G (i,0) := by
    induction i with
    | zero => simpa using base
    | succ i ih => simpa using (propagate i 0 ih).1
  have h₁ (i j : ℕ) : F (i,j)=G (i,j) := by
    induction j with
    | zero => simpa using h₀ i
    | succ j ih => simpa using (propagate i j ih).2
  funext p
  rcases p with ⟨i,j⟩
  simpa using h₁ i.val j.val

private def baseLift {x y : ℕ} (c : Colouring x y) : ℕ → Fin 4
  | 0 => 0
  | i+1 => heightShift (baseLift c i) (c.val ((i,0),2))

/-- Lift a colouring on the universal Cartesian cover of its torus
with height zero at the origin. Nontrivial height monodromy is permitted. -/
def liftHeight {x y : ℕ} (c : Colouring x y) (i : ℕ) : ℕ → Fin 4
  | 0 => baseLift c i
  | j+1 => heightShift (liftHeight c i j) (c.val ((i,j),1))

private theorem lift_square {x y : ℕ} (c : Colouring x y) (i j : ℕ) :
    heightShift (heightShift (liftHeight c i j) (c.val ((i,j),2))) (c.val ((i+1,j),1))=
      heightShift (heightShift (liftHeight c i j) (c.val ((i,j),1))) (c.val ((i,j+1),2)) ∧
    heightEdge (heightShift (liftHeight c i j) (c.val ((i,j),2)))
      (heightShift (liftHeight c i j) (c.val ((i,j),1)))=c.val ((i,j),0) := by
  apply height_square
  · convert c.property (((i,j) : Cell x y),false) using 1
    funext d; fin_cases d <;> rfl
  · convert c.property (((i,j) : Cell x y),true) using 1
    funext d; fin_cases d <;> rfl

theorem liftHeight_horizontal {x y : ℕ} (c : Colouring x y) (i j : ℕ) : liftHeight c (i+1) j=heightShift (liftHeight c i j) (c.val ((i,j),2)) := by
  induction j with
  | zero => simp [liftHeight,baseLift]
  | succ j ih =>
    change heightShift (liftHeight c (i+1) j) (c.val (((i+1:ℕ),j),1))=_
    rw [ih]
    simpa [Nat.cast_succ,liftHeight] using (lift_square c i j).1

theorem liftHeight_edges {x y : ℕ} (c : Colouring x y) (i j : ℕ) :
    heightEdge (liftHeight c i j) (liftHeight c (i+1) j)=c.val ((i,j),2) ∧
    heightEdge (liftHeight c i j) (liftHeight c i (j+1))=c.val ((i,j),1) ∧
    heightEdge (liftHeight c (i+1) j) (liftHeight c i (j+1))=c.val ((i,j),0) := by
  rw [liftHeight_horizontal]
  exact ⟨height_edge_shift _ _,height_edge_shift _ _,(lift_square c i j).2⟩

end Baxter.XYZ.Honeycomb

