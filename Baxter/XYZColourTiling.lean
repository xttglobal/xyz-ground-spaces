/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourSectors
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

private def tileCoord (x : ℕ) [NeZero x] : Fin 6 × ZMod x ≃ ZMod (6*x) :=
  ((Equiv.refl _).prodCongr (ZMod.finEquiv x).symm.toEquiv).trans
    (finProdFinEquiv.trans (ZMod.finEquiv (6*x)).toEquiv)

private theorem fin_cast (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i=(i.val:ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (ZMod.natCast_zmod_val (n:=n+1) i).symm

private theorem val_index (n : ℕ) [NeZero n] (i : ZMod n) :
    ((ZMod.finEquiv n).symm i).val=i.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

private theorem tile_coord (x : ℕ) [NeZero x] (k : Fin 6) (u : ZMod x) :
    tileCoord x (k,u)=((u.val+x*k.val:ℕ):ZMod (6*x)) := by
  change ZMod.finEquiv (6*x) (finProdFinEquiv (k,(ZMod.finEquiv x).symm u))=_
  rw [fin_cast]
  simp [finProdFinEquiv,val_index]

private def smallCoord (x : ℕ) : ZMod (6*x) →+* ZMod x :=
  ZMod.castHom (dvd_mul_left x 6) _

private theorem small_tile (x : ℕ) [NeZero x] (k : Fin 6) (u : ZMod x) :
    smallCoord x (tileCoord x (k,u))=u := by
  rw [tile_coord,map_natCast]
  simp [Nat.cast_add,Nat.cast_mul]

private theorem small_eq (x : ℕ) [NeZero x] (i : ZMod (6*x)) :
    ((tileCoord x).symm i).2=smallCoord x i := by
  obtain ⟨⟨k,u⟩,rfl⟩ := (tileCoord x).surjective i
  simp [small_tile]

private theorem interior_next (x : ℕ) [NeZero x] (k : Fin 6) (u : ZMod x)
    (hu : u+1≠0) : tileCoord x (k,u)+1=tileCoord x (k,u+1) := by
  have h : u.val+1<x := by
    by_contra! h
    have e : u.val+1=x := by have := u.val_lt; omega
    apply hu
    calc
      u+1=((u.val+1:ℕ):ZMod x) := by simp [Nat.cast_add]
      _=0 := by rw [e,ZMod.natCast_self]
  have e : (u+1).val=u.val+1 := by
    have hu' : u+1=((u.val+1:ℕ):ZMod x) := by simp [Nat.cast_add]
    rw [hu',ZMod.val_natCast,Nat.mod_eq_of_lt h]
  rw [tile_coord,tile_coord,e]
  push_cast
  ring

private abbrev Seam (x y : ℕ) := (ZMod y → Fin 3) × (Fin 3 → Fin (x+1))

def bottom {x y : ℕ} (c : Colouring x y) : BoundaryRow x := fun i => c.val ((i,0),2)

private def seam {x y : ℕ} [NeZero x] (c : Colouring x y) : Seam x y :=
  (fun j => c.val ((0,j),1),fun a => ⟨rowMultiplicity (bottom c) a,by
    have h : rowMultiplicity (bottom c) a≤∑ _i : ZMod x,1 := by
      unfold rowMultiplicity
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> omega
    simpa [ZMod.card] using Nat.lt_succ_of_le h⟩)

private abbrev Fibre {x y : ℕ} [NeZero x] (s : Seam x y) :=
  {c : Colouring x y // seam c=s}

private def paste {x y : ℕ} [NeZero x] {s : Seam x y} (c : Fin 6 → Fibre s) :
    Colouring (6*x) y := by
  let f (e : Edge (6*x) y) := ((c ((tileCoord x).symm e.1.1).1).val).val
    ((((tileCoord x).symm e.1.1).2,e.1.2),e.2)
  have atTile (k : Fin 6) (u : ZMod x) (j : ZMod y) (a : Fin 3) :
      f ((tileCoord x (k,u),j),a)=(c k).val.val ((u,j),a) := by simp [f]
  have cut (k : Fin 6) (j : ZMod y) : (c k).val.val ((0,j),1)=s.1 j :=
    congrFun (congrArg Prod.fst (c k).property) j
  have next (k : Fin 6) (u : ZMod x) (j : ZMod y) :
      f ((tileCoord x (k,u)+1,j),1)=(c k).val.val ((u+1,j),1) := by
    by_cases h : u+1=0
    · have ec : ((tileCoord x).symm (tileCoord x (k,u)+1)).2=0 := by
        rw [small_eq,map_add,small_tile,map_one,h]
      simp only [f,ec,h,cut]
    · rw [interior_next x k u h,atTile]
  refine ⟨f,?_⟩
  rintro ⟨⟨i,j⟩,b⟩
  obtain ⟨⟨k,u⟩,rfl⟩ := (tileCoord x).surjective i
  convert (c k).val.property ((u,j),b) using 1
  funext d
  cases b <;> fin_cases d <;> first | apply atTile | apply next

private theorem paste_entry {x y : ℕ} [NeZero x] {s : Seam x y} (c : Fin 6 → Fibre s)
    (k : Fin 6) (u : ZMod x) (j : ZMod y) (a : Fin 3) :
    (paste c).val ((tileCoord x (k,u),j),a)=(c k).val.val ((u,j),a) := by
  simp [paste]

private theorem paste_injective {x y : ℕ} [NeZero x] {s : Seam x y} :
    Function.Injective (paste (x:=x) (y:=y) (s:=s)) := by
  intro c d e
  funext k
  apply Subtype.ext
  apply Subtype.ext
  funext u
  rcases u with ⟨⟨u,j⟩,a⟩
  simpa only [paste_entry] using congrArg (fun t : Colouring (6*x) y =>
    t.val ((tileCoord x (k,u),j),a)) e

private theorem paste_count {x y : ℕ} [NeZero x] {s : Seam x y} (c : Fin 6 → Fibre s)
    (a : Fin 3) : rowMultiplicity (bottom (paste c)) a=6*(s.2 a).val := by
  unfold rowMultiplicity
  rw [←Equiv.sum_comp (tileCoord x),Fintype.sum_prod_type]
  have h (k : Fin 6) : rowMultiplicity (bottom (c k).val) a=(s.2 a).val :=
    congrArg Fin.val (congrFun (congrArg Prod.snd (c k).property) a)
  simp only [bottom,paste_entry]
  change (∑ k : Fin 6,rowMultiplicity (bottom (c k).val) a)=_
  simp [h]

/-- Periodic colourings whose bottom vertical edge multiplicities are even. -/
abbrev EvenColouring (x y : ℕ) [NeZero x] :=
  {c : Colouring x y // ∀ a,Even (rowMultiplicity (bottom c) a)}

private theorem large_fibre {A B : Type*} [Finite A] [Fintype B] [Nonempty B] (f : A → B) :
    ∃ b,Nat.card A≤Nat.card B*Nat.card {a // f a=b} := by
  classical
  let n (b : B) := Nat.card {a // f a=b}
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
  refine ⟨b,?_⟩
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  calc
    _ ≤ ∑ _i : B,n b := Finset.sum_le_sum (fun i hi => hb i hi)
    _ = _ := by simp [n,Nat.card_eq_fintype_card]

/-- Six independently chosen tori can be joined along a common horizontal
cut. The seam and three vertical populations cost at most 3^y (x+1)^3
choices. This bounds the rectangular count by even sectors. -/
theorem colour_count_even_tiling (x y : ℕ) [NeZero x] [NeZero y] :
    (Nat.card (Colouring x y))^6≤(3^y*(x+1)^3)^6*Nat.card (EvenColouring (6*x) y) := by
  classical
  obtain ⟨s,hs⟩ := large_fibre (seam (x:=x) (y:=y))
  let f (c : Fin 6 → Fibre s) : EvenColouring (6*x) y :=
    ⟨paste c,fun a => ⟨3*(s.2 a).val,by rw [paste_count]; omega⟩⟩
  have hi : Function.Injective f := fun _ _ e => paste_injective (congrArg Subtype.val e)
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun,Nat.card_fin] at h
  have card : Nat.card (Seam x y)=3^y*(x+1)^3 := by
    simp [Seam]
  rw [card] at hs
  exact (Nat.pow_le_pow_left hs 6).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ h)

end Baxter.XYZ.Honeycomb
