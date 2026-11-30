/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingPlacement

noncomputable section
namespace Baxter.XYZ.Honeycomb

def heightPeriodic {x y : ℕ} (b : Cell x y → Fin 4) (p : HeightPoint) := b (p.1,p.2)

private theorem triple_ne {α : Type*} (a b c : α) (h : Function.Injective ![a,b,c]) :
    a≠b ∧ a≠c ∧ b≠c := ⟨fun e => (by decide : (0:Fin 3)≠1) (h (a₁:=0) (a₂:=1) e),
      fun e => (by decide : (0:Fin 3)≠2) (h (a₁:=0) (a₂:=2) e),
      fun e => (by decide : (1:Fin 3)≠2) (h (a₁:=1) (a₂:=2) e)⟩

theorem periodic_proper {x y : ℕ} (b : Cell x y → Fin 4) (hb : properHeights b) (p q : HeightPoint)
    (h : heightAdjacent p q) : heightPeriodic b p≠heightPeriodic b q := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨u,v⟩
  have direction : (u=i+1 ∧ v=j) ∨ (u=i ∧ v=j+1) ∨ (u=i-1 ∧ v=j+1) ∨
      (u=i-1 ∧ v=j) ∨ (u=i ∧ v=j-1) ∨ (u=i+1 ∧ v=j-1) := by
    unfold heightAdjacent at h
    simp only [ne_eq,Prod.mk.injEq] at h
    omega
  rcases direction with ⟨eu,ev⟩|⟨eu,ev⟩|⟨eu,ev⟩|⟨eu,ev⟩|⟨eu,ev⟩|⟨eu,ev⟩ <;> subst u <;> subst v
  · simpa [heightPeriodic] using (triple_ne _ _ _ (hb i j).1).1
  · simpa [heightPeriodic] using (triple_ne _ _ _ (hb i j).1).2.1
  · simpa [heightPeriodic] using (triple_ne _ _ _ (hb (i-1) j).1).2.2
  · simpa [heightPeriodic] using (triple_ne _ _ _ (hb (i-1) j).1).1.symm
  · simpa [heightPeriodic] using (triple_ne _ _ _ (hb i (j-1)).1).2.1.symm
  · simpa [heightPeriodic] using (triple_ne _ _ _ (hb i (j-1)).1).2.2.symm

def liftCell {x y : ℕ} [NeZero x] [NeZero y] (p : Cell x y) : HeightPoint := (p.1.val,p.2.val)

private theorem triple_inj {a b c : Fin 4} (h : a≠b ∧ a≠c ∧ b≠c) : Function.Injective ![a,b,c] := by
  have H : ∀ a b c : Fin 4,a≠b ∧ a≠c ∧ b≠c → Function.Injective ![a,b,c] := by decide
  exact H a b c h

theorem torus_insert {I : Type*} {L x y : ℕ} [NeZero x] [NeZero y] (P : HexPlacement I L)
    {axes : TriAxes L} (F : I → Fin 6 → TrianglePatch L axes) (b : Cell x y → Fin 4) (hb : properHeights b)
    (reg : ∀ t p,heightOffset p (P.centre t)∈hexInterior L →
      0<p.1 ∧ p.1<x ∧ 0<p.2 ∧ p.2<y)
    (crystal : ∀ t p,heightOffset p (P.centre t)∈hexRegion L → heightPeriodic b p=heightPhase (heightOffset p (P.centre t))) :
    properHeights (fun c : Cell x y => P.pasteHeight F (heightPeriodic b) (liftCell c)) := by
  let H := P.pasteHeight F (heightPeriodic b)
  have canon {p : HeightPoint} (hi : 0≤p.1 ∧ p.1≤x) (hj : 0≤p.2 ∧ p.2≤y) :
      H (liftCell (x:=x) (y:=y) (p.1,p.2))=H p := by
    let c : Cell x y := (p.1,p.2)
    have small {n : ℕ} [NeZero n] (a : ℤ) (ha : 0≤a) (hb : a<n) : ((a:ZMod n).val:ℤ)=a := by
      have eq : a=(a.toNat:ℤ) := by omega
      rw [eq,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    by_cases h : p.1<x ∧ p.2<y
    · have he : liftCell c=p := Prod.ext (small p.1 hi.1 h.1) (small p.2 hj.1 h.2)
      exact congrArg H he
    · have side : p.1=x ∨ p.2=y := by omega
      have hc : (liftCell c).1=0 ∨ (liftCell c).2=0 := by
        rcases side with hx|hy
        · left; simp [liftCell,c,hx]
        · right; simp [liftCell,c,hy]
      rw [show H (liftCell c)=heightPeriodic b (liftCell c) from P.paste_outside F _ (fun t ht => by
          have := reg t _ ht; omega),
        show H p=heightPeriodic b p from P.paste_outside F _ (fun t ht => by have := reg t _ ht; omega)]
      simp [heightPeriodic,liftCell,c]
  intro i j
  let a : HeightPoint := ((i.val:ℤ),(j.val:ℤ))
  let u : HeightPoint := ((i.val:ℤ)+1,(j.val:ℤ))
  let v : HeightPoint := ((i.val:ℤ),(j.val:ℤ)+1)
  let d : HeightPoint := ((i.val:ℤ)+1,(j.val:ℤ)+1)
  have vals {p : HeightPoint} (hi : 0≤p.1 ∧ p.1≤x) (hj : 0≤p.2 ∧ p.2≤y) := canon hi hj
  have A : H (liftCell (i,j))=H a := rfl
  have U : H (liftCell (i+1,j))=H u := by simpa [u] using vals (p:=u) (by have := i.val_lt; dsimp [u]; omega) (by have := j.val_lt; dsimp [u]; omega)
  have V : H (liftCell (i,j+1))=H v := by simpa [v] using vals (p:=v) (by have := i.val_lt; dsimp [v]; omega) (by have := j.val_lt; dsimp [v]; omega)
  have D : H (liftCell (i+1,j+1))=H d := by simpa [d] using vals (p:=d) (by have := i.val_lt; dsimp [d]; omega) (by have := j.val_lt; dsimp [d]; omega)
  change Function.Injective ![H (liftCell (i,j)),H (liftCell (i+1,j)),H (liftCell (i,j+1))] ∧
    Function.Injective ![H (liftCell (i+1,j+1)),H (liftCell (i+1,j)),H (liftCell (i,j+1))]
  rw [A,U,V,D]
  have ne := P.paste_proper F (heightPeriodic b) (periodic_proper _ hb) crystal
  constructor <;> apply triple_inj <;> refine ⟨ne _ _ ?_,ne _ _ ?_,ne _ _ ?_⟩ <;>
    simp [heightAdjacent,a,u,v,d,Prod.ext_iff]
  all_goals omega

end Baxter.XYZ.Honeycomb

