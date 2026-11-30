/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingHexagonBoundary

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Honeycomb

def heightOffset (p c : HeightPoint) : HeightPoint := (p.1-c.1,p.2-c.2)

theorem heightAdjacent_symm {p q : HeightPoint} (h : heightAdjacent p q) : heightAdjacent q p := by
  unfold heightAdjacent at *
  exact ⟨h.1.symm,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem heightAdjacent_offset {p q : HeightPoint} (c : HeightPoint) (h : heightAdjacent p q) :
    heightAdjacent (heightOffset p c) (heightOffset q c) := by
  unfold heightAdjacent heightOffset at *
  simp only [ne_eq,Prod.ext_iff] at *
  omega

structure HexPlacement (I : Type*) (L : ℕ) where
  centre : I → HeightPoint
  separate : ∀ {s t : I} {p : HeightPoint},
    heightOffset p (centre s)∈hexInterior L → heightOffset p (centre t)∈hexRegion L → s=t

namespace HexPlacement
variable {I : Type*} {L : ℕ} {axes : TriAxes L} (P : HexPlacement I L)
variable (F : I → Fin 6 → TrianglePatch L axes) (b : HeightPoint → Fin 4)

def pasteHeight (p : HeightPoint) : Fin 4 :=
  if h : ∃ t,heightOffset p (P.centre t)∈hexInterior L then
    hexRead (F h.choose) ⟨_,hexInterior_le L h.choose_spec⟩ else b p

theorem paste_outside {p : HeightPoint} (hn : ∀ t,heightOffset p (P.centre t)∉hexInterior L) :
    P.pasteHeight F b p=b p := dif_neg (fun ⟨t,h⟩ => hn t h)

theorem paste_closed
    (crystal : ∀ t p,heightOffset p (P.centre t)∈hexRegion L → b p=heightPhase (heightOffset p (P.centre t)))
    (t : I) (p : HeightPoint) (h : heightOffset p (P.centre t)∈hexRegion L) :
    P.pasteHeight F b p=hexRead (F t) ⟨_,h⟩ := by
  unfold pasteHeight
  split
  next H =>
    have he := P.separate H.choose_spec h
    subst t
    rfl
  next hn =>
    exact (crystal t p h).trans (hexRead_boundary (F t) ⟨heightOffset p (P.centre t),h⟩ (fun ii => hn ⟨t,ii⟩)).symm

theorem paste_proper
    (proper : ∀ p q,heightAdjacent p q → b p≠b q)
    (crystal : ∀ t p,heightOffset p (P.centre t)∈hexRegion L → b p=heightPhase (heightOffset p (P.centre t)))
    (p q : HeightPoint) (h : heightAdjacent p q) : P.pasteHeight F b p≠P.pasteHeight F b q := by
  have step {p q : HeightPoint} (t : I) (hp : heightOffset p (P.centre t)∈hexInterior L) (hh : heightAdjacent p q) :
      P.pasteHeight F b p≠P.pasteHeight F b q := by
    have h' := heightAdjacent_offset (P.centre t) hh
    have hq := hexInterior_neighbor hp h'
    rw [P.paste_closed F b crystal t p (hexInterior_le _ hp),P.paste_closed F b crystal t q hq]
    exact hexRead_proper _ _ _ h'
  by_cases ha : ∃ t,heightOffset p (P.centre t)∈hexInterior L
  · exact step _ ha.choose_spec h
  by_cases hb : ∃ t,heightOffset q (P.centre t)∈hexInterior L
  · exact (step _ hb.choose_spec (heightAdjacent_symm h)).symm
  rw [P.paste_outside F b (fun t hh => ha ⟨t,hh⟩),P.paste_outside F b (fun t hh => hb ⟨t,hh⟩)]
  exact proper p q h

theorem paste_detect {G : I → Fin 6 → TrianglePatch L axes}
    (crystal : ∀ t p,heightOffset p (P.centre t)∈hexRegion L → b p=heightPhase (heightOffset p (P.centre t)))
    (readEq : ∀ t p,heightOffset p (P.centre t)∈hexInterior L → P.pasteHeight F b p=P.pasteHeight G b p) :
    F=G := by
  funext t s
  apply Subtype.ext
  funext u
  have hu := u.property
  change 0≤u.val.1 ∧ 0≤u.val.2 ∧ u.val.1+u.val.2≤L at hu
  by_cases he : u.val.1+u.val.2=(L:ℤ)
  · rw [(F t s).property.2.2.2 _ he,(G t s).property.2.2.2 _ he]
  let off := rayPoint s u.val.1 u.val.2
  let p : HeightPoint := ((P.centre t).1+off.1,(P.centre t).2+off.2)
  have ho : heightOffset p (P.centre t)=off := by simp [heightOffset,p]
  have hi : heightOffset p (P.centre t)∈hexInterior L := ho ▸ rayPoint_interior s u (by omega)
  have hc := hexInterior_le _ hi
  have h := readEq t p hi
  rw [P.paste_closed F b crystal t p hc,P.paste_closed G b crystal t p hc] at h
  have hc' : off∈hexRegion L := ho ▸ hc
  have vert : (⟨_,hc⟩ : ↥(hexRegion L))=⟨off,hc'⟩ := Subtype.ext ho
  rwa [vert,rayPoint_read,rayPoint_read] at h

end HexPlacement
end Baxter.XYZ.Honeycomb

