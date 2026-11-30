/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourTransfer

noncomputable section
namespace Baxter.XYZ.Honeycomb

/-- Consecutive positions in a three-site or four-site coordinate block.
At the last position either kind of block may follow. -/
def paddingStep (i j : Fin 7) : Prop :=
  if i=2 ∨ i=6 then j=0 ∨ j=3 else j.val=i.val+1

instance (i j : Fin 7) : Decidable (paddingStep i j) := by unfold paddingStep; infer_instance

/-- The four triangular height patches share their two boundary words.
Rows index the vertical coordinate and columns index the horizontal one. -/
def paddingColour (i j : Fin 7) : Fin 4 :=
  ![![0,1,2,0,1,2,3], ![2,0,1,2,3,0,1], ![1,2,0,1,2,3,0],
    ![0,1,2,0,1,2,3], ![3,0,1,3,0,1,2], ![2,3,0,2,3,0,1], ![1,2,3,1,2,3,0]] j i

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem padding_triangles : ∀ i i' j j' : Fin 7,paddingStep i i' → paddingStep j j' →
    Function.Injective ![paddingColour i j,paddingColour i' j,paddingColour i j'] ∧
    Function.Injective ![paddingColour i' j',paddingColour i' j,paddingColour i j'] := by decide

def paddingAxis (q : ℕ) (i : ℕ) : Fin 7 :=
  if i<3*q then ⟨i%3,by omega⟩ else ⟨3+(i-3*q)%4,by omega⟩

private theorem paddingAxis_step (q r : ℕ) {i : ℕ} (hi : i<3*q+4*r) :
    paddingStep (paddingAxis q i) (paddingAxis q ((i+1)%(3*q+4*r))) := by
  have mod3 (e : i+1=3*q) : i%3=2 := by
    have h := congrArg (·%3) e
    rw [Nat.add_mod] at h
    simp at h
    omega
  by_cases step : i+1=3*q+4*r
  · rw [step,Nat.mod_self]
    unfold paddingStep paddingAxis
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  rw [Nat.mod_eq_of_lt (show i+1<3*q+4*r by omega)]
  unfold paddingStep paddingAxis
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

def properHeights {x y : ℕ} (f : Cell x y → Fin 4) : Prop :=
  ∀ i j,Function.Injective ![f (i,j),f (i+1,j),f (i,j+1)] ∧
    Function.Injective ![f (i+1,j+1),f (i+1,j),f (i,j+1)]

private theorem val_next {n : ℕ} [NeZero n] (i : ZMod n) : (i+1).val=(i.val+1)%n := by
  have h : i+1=((i.val+1:ℕ):ZMod n) := by simp
  rw [h,ZMod.val_natCast]

/-- Every length at least eight has a three-block core and at most two
four-blocks. The defect region therefore has width at most eight sites. -/
theorem padding_period (x : ℕ) (hx : 8≤x) : ∃ q r,r≤2 ∧ x=3*q+4*r := by
  refine ⟨(x-4*(x%3))/3,x%3,by omega,by omega⟩

private theorem core_colour : ∀ a b : Fin 3,(paddingColour (Fin.castLE (by decide : 3≤7) a)
    (Fin.castLE (by decide : 3≤7) b)).val=(a.val+3-b.val)%3 := by decide

/-- Periodic proper four-colour heights with a crystalline core in both
coordinates, for every pair of periods and every such block decomposition. -/
theorem rectangular_crystalline_core (x y q r u v : ℕ) [NeZero x] [NeZero y]
    (hx : x=3*q+4*r) (hy : y=3*u+4*v) :
    ∃ f : Cell x y → Fin 4,properHeights f ∧ ∀ i : ZMod x,∀ j : ZMod y,
      i.val<3*q → j.val<3*u → (f (i,j)).val=(i.val%3+3-j.val%3)%3 := by
  let f (c : Cell x y) := paddingColour (paddingAxis q c.1.val) (paddingAxis u c.2.val)
  refine ⟨f,?_,?_⟩
  · intro i j
    have h (i : ZMod x) : paddingStep (paddingAxis q i.val) (paddingAxis q (i+1).val) := by
      rw [val_next]
      simpa only [←hx] using paddingAxis_step q r (hx ▸ i.val_lt)
    have g (j : ZMod y) : paddingStep (paddingAxis u j.val) (paddingAxis u (j+1).val) := by
      rw [val_next]
      simpa only [←hy] using paddingAxis_step u v (hy ▸ j.val_lt)
    exact padding_triangles _ _ _ _ (h i) (g j)
  · intro i j hi hj
    simp only [f,paddingAxis,if_pos hi,if_pos hj]
    exact core_colour ⟨i.val%3,by omega⟩ ⟨j.val%3,by omega⟩

end Baxter.XYZ.Honeycomb

