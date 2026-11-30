/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingTorus

noncomputable section
namespace Baxter.XYZ.Honeycomb

def packingQuotient (x L : ℕ) := ((x-9)/L-1)/3

private theorem packing_length {L x : ℕ} (h : 0<packingQuotient x L) :
    (3*packingQuotient x L+1)*L≤x-9 := by
  have he : 3*packingQuotient x L+1≤(x-9)/L := by unfold packingQuotient at *; omega
  exact (Nat.mul_le_mul_right _ he).trans (Nat.div_mul_le_self _ _)

theorem triangle_packing_bound {L : ℕ} (hL : 0<L) (axes : TriAxes L) (x y : ℕ)
    [NeZero x] [NeZero y] (hx : 9≤x) (hy : 9≤y) :
    Nat.card (TrianglePatch L axes)^(18*packingQuotient x L*packingQuotient y L)≤Nat.card (Colouring x y) := by
  classical
  let q := packingQuotient x L
  let r := packingQuotient y L
  let I := PackCentre q r
  let P : HexPlacement I L := rectangularPlacement L hL
  obtain ⟨a,b,hb,hx'⟩ := padding_period x (by omega)
  obtain ⟨c,d,hd,hy'⟩ := padding_period y (by omega)
  obtain ⟨B,proper,core⟩ := rectangular_crystalline_core x y a b c d hx' hy'
  have bounds (t : I) (p : HeightPoint) (h : heightOffset p (P.centre t)∈hexRegion L) :
      0≤p.1 ∧ p.1<3*a ∧ 0≤p.2 ∧ p.2<3*c := by
    have xB := packing_length (x:=x) (L:=L) (show 0<q from Nat.zero_lt_of_lt t.1.isLt)
    have yB := packing_length (x:=y) (L:=L) (show 0<r from Nat.zero_lt_of_lt t.2.1.isLt)
    have H := packing_bounds L t h
    change 0≤p.1 ∧ p.1≤((3*q+1)*L:ℕ) ∧ 0≤p.2 ∧ p.2≤((3*r+1)*L:ℕ) at H
    change (3*q+1)*L≤x-9 at xB
    change (3*r+1)*L≤y-9 at yB
    omega
  have interior (t : I) (p : HeightPoint) (h : heightOffset p (P.centre t)∈hexInterior L) :
      0<p.1 ∧ p.1<x ∧ 0<p.2 ∧ p.2<y := by
    have H := bounds t p (hexInterior_le _ h)
    have A := bounds t (p.1-1,p.2) (hexInterior_neighbor h (heightAdjacent_offset _ (by
      simp [heightAdjacent,Prod.ext_iff]
      omega)))
    have D := bounds t (p.1,p.2-1) (hexInterior_neighbor h (heightAdjacent_offset _ (by
      simp [heightAdjacent,Prod.ext_iff]
      omega)))
    simp only at A D
    omega
  have lift (p : HeightPoint) (h : 0≤p.1 ∧ p.1<x ∧ 0≤p.2 ∧ p.2<y) :
      liftCell (x:=x) (y:=y) (p.1,p.2)=p := by
    have H {n : ℕ} [NeZero n] (i : ℤ) (lo : 0 ≤ i) (hi : i<n) : ((i:ZMod n).val:ℤ)=i := by
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le lo
      rw [Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact Prod.ext (H _ h.1 h.2.1) (H _ h.2.2.1 h.2.2.2)
  have crystal (t : I) (p : HeightPoint) (h : heightOffset p (P.centre t)∈hexRegion L) :
      heightPeriodic B p=heightPhase (heightOffset p (P.centre t)) := by
    have R := bounds t p h
    have eq := lift p (by omega)
    have i := congrArg Prod.fst eq
    have j := congrArg Prod.snd eq
    change ((p.1:ZMod x).val:ℤ)=p.1 at i
    change ((p.2:ZMod y).val:ℤ)=p.2 at j
    rw [show P.centre t=physicalCentre L t from rfl,centre_phase]
    apply Fin.ext
    have HH := core (p.1:ZMod x) (p.2:ZMod y) (by omega) (by omega)
    change (B (p.1,p.2)).val=_
    rw [HH]
    change ((p.1:ZMod x).val%3+3-(p.2:ZMod y).val%3)%3=((p.1-p.2)%3).toNat
    omega
  let Fill := I → Fin 6 → TrianglePatch L axes
  let H (F : Fill) (w : Cell x y) := P.pasteHeight F (heightPeriodic B) (liftCell w)
  have hp (F : Fill) : properHeights (H F) := torus_insert P F B proper interior crystal
  let pack (F : Fill) : Colouring x y := heightColouring (H F) (hp F)
  have injective : Function.Injective pack := by
    intro F G e
    have origin (K : Fill) : H K (0,0)=heightPeriodic B (liftCell (0,0)) :=
      P.paste_outside K _ (fun t ht => by have := interior t _ ht; simp [liftCell] at this)
    have same := heightColouring_inj_fixed (H F) (H G) (hp F) (hp G) ((origin F).trans (origin G).symm) e
    apply P.paste_detect F _ crystal
    intro t p h
    have H' := interior t p h
    have he := congrFun same ((p.1,p.2) : Cell x y)
    change P.pasteHeight F _ _=P.pasteHeight G _ _ at he
    rwa [lift p (by omega)] at he
  have cnt := Nat.card_le_card_of_injective pack injective
  change Nat.card (PackCentre q r → Fin 6 → TrianglePatch L axes)≤_ at cnt
  simp only [PackCentre,Nat.card_fun,Nat.card_prod,Nat.card_fin,←pow_mul] at cnt
  convert cnt using 2
  dsimp only [q,r]
  ring

end Baxter.XYZ.Honeycomb

