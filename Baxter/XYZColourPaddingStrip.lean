/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingCylinder
import Baxter.XYZColourPaddingHeights

noncomputable section
namespace Baxter.XYZ.Honeycomb

def heightTranslate (d h : Fin 4) : Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] d h

theorem heightTranslate_inv : ∀ d h : Fin 4,heightTranslate d (heightTranslate d h)=h := by decide

theorem heightTranslate_inj (d : Fin 4) : Function.Injective (heightTranslate d) :=
  fun a b e => by simpa only [heightTranslate_inv] using congrArg (heightTranslate d) e

def shortPhase (n : ℕ) : Fin 4 := ⟨n%3,by omega⟩

def phaseIndex (n : ℕ) : Fin 3 := ⟨n%3,by omega⟩

theorem phaseIndex_succ (n : ℕ) : phaseIndex (n+1)=phaseIndex n+1 := by
  apply Fin.ext
  change (n+1)%3=(n%3+1)%3
  omega

theorem shortPhase_step (h : Fin 4) (n : ℕ) :
    heightShift (heightTranslate h (shortPhase n)) (phaseIndex n)=heightTranslate h (shortPhase (n+1)) := by
  have step : ∀ h : Fin 4,∀ d : Fin 3,
      heightShift (heightTranslate h (Fin.castLE (by decide : 3≤4) d)) d=
        heightTranslate h (Fin.castLE (by decide : 3≤4) (d+1)) := by decide
  have E := step h (phaseIndex n)
  rw [←phaseIndex_succ] at E
  exact E

theorem phaseWord_nat (k i : ℕ) : phaseWord k 0 (i:ZMod (3*k))=phaseIndex i := by
  induction i with
  | zero => simp [phaseIndex]
  | succ i ih => rw [Nat.cast_succ,phaseWord_step,ih,phaseIndex_succ]

theorem height_row {k y : ℕ} (c : BasedColouring (3*k) y (phaseWord k 0)) (i j : ℕ)
    (hj : (j:ZMod y)=0) :
    liftHeight c.val i j=heightTranslate (liftHeight c.val 0 j) (shortPhase i) := by
  induction i with
  | zero =>
    have H : ∀ a : Fin 4,heightTranslate a 0=a := by decide
    exact (H _).symm
  | succ i ih =>
    rw [liftHeight_horizontal,ih,hj]
    have he := congrFun c.property (i:ZMod (3*k))
    change c.val.val ((i,0),2)=_ at he
    rw [he,phaseWord_nat,shortPhase_step]

def seamHeight {y : ℕ} (s : ZMod y → Fin 3) : ℕ → Fin 4
  | 0 => 0
  | j+1 => heightShift (seamHeight s j) (s j)

theorem lift_left {x y : ℕ} (c : Colouring x y) (j : ℕ) : liftHeight c 0 j=seamHeight (sideSeam c) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [liftHeight,seamHeight,ih]; simp [sideSeam]

theorem lift_right {k y : ℕ} (c : BasedColouring (3*k) y (phaseWord k 0)) (j : ℕ) :
    liftHeight c.val (3*k) j=liftHeight c.val 0 j := by
  induction j with
  | zero =>
    have h := height_row c (3*k) 0 (by simp)
    have eq : shortPhase (3*k)=0 := Fin.ext (by simp [shortPhase])
    rw [eq] at h
    exact h
  | succ j ih => simp [liftHeight,ih]

theorem lift_square_proper {x y : ℕ} (c : Colouring x y) (i j : ℕ) :
    Function.Injective ![liftHeight c i j,liftHeight c (i+1) j,liftHeight c i (j+1)] ∧
    Function.Injective ![liftHeight c (i+1) (j+1),liftHeight c (i+1) j,liftHeight c i (j+1)] := by
  have lower : ∀ a b c : Fin 4,Function.Injective ![heightEdge b c,heightEdge a c,heightEdge a b] →
      Function.Injective ![a,b,c] := by decide
  have upper : ∀ a b c : Fin 4,Function.Injective ![heightEdge b c,heightEdge b a,heightEdge c a] →
      Function.Injective ![a,b,c] := by decide
  have H := liftHeight_edges c i j
  constructor
  · apply lower
    rw [H.1,H.2.1,H.2.2]
    convert c.property (((i,j) : Cell x y),false) using 1
    funext d; fin_cases d <;> rfl
  · apply upper
    rw [H.2.2,(liftHeight_edges c (i+1) j).2.1,(liftHeight_edges c i (j+1)).1]
    convert c.property (((i,j) : Cell x y),true) using 1
    funext d; fin_cases d <;> simp [Nat.cast_succ,honeycombFace,Matrix.cons_val]

theorem lift_rectangle_injective {x y : ℕ} [NeZero x] [NeZero y] {c d : Colouring x y}
    (eq : ∀ i≤x,∀ j≤y,liftHeight c i j=liftHeight d i j) : c=d := by
  apply Subtype.ext
  funext e
  rcases e with ⟨⟨a,b⟩,s⟩
  have hi := a.val_lt
  have hj := b.val_lt
  have h := liftHeight_edges c a.val b.val
  have g := liftHeight_edges d a.val b.val
  rw [eq _ (by omega) _ (by omega),eq (a.val+1) (by omega) _ (by omega),
    eq _ (by omega) (b.val+1) (by omega)] at h
  fin_cases s
  · change c.val ((a,b),0)=d.val ((a,b),0)
    simpa only [ZMod.natCast_zmod_val] using h.2.2.symm.trans g.2.2
  · change c.val ((a,b),1)=d.val ((a,b),1)
    simpa only [ZMod.natCast_zmod_val] using h.2.1.symm.trans g.2.1
  · change c.val ((a,b),2)=d.val ((a,b),2)
    simpa only [ZMod.natCast_zmod_val] using h.1.symm.trans g.1

end Baxter.XYZ.Honeycomb

