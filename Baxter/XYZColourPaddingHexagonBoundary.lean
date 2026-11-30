/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingHexagon

noncomputable section
namespace Baxter.XYZ.Honeycomb

def hexInterior (L : ℕ) : Set HeightPoint :=
  {p | -(L:ℤ)<p.1 ∧ p.1<L ∧ -(L:ℤ)<p.2 ∧ p.2<L ∧ -(L:ℤ)<p.1+p.2 ∧ p.1+p.2<L}

theorem hexInterior_le (L : ℕ) : hexInterior L⊆hexRegion L := by
  intro u h
  unfold hexInterior hexRegion at *
  simp only [Set.mem_setOf_eq] at *
  omega

theorem hexInterior_neighbor {L : ℕ} {p q : HeightPoint} (h : p∈hexInterior L) (e : heightAdjacent p q) :
    q∈hexRegion L := by
  unfold hexInterior hexRegion at *
  simp only [Set.mem_setOf_eq] at *
  unfold heightAdjacent at e
  omega

theorem hexRead_boundary {L : ℕ} {axes : TriAxes L} (family : Fin 6 → TrianglePatch L axes)
    (p : ↥(hexRegion L)) (h : p.val∉hexInterior L) : hexRead family p=heightPhase p.val := by
  let s := wedge p.val
  have hs := wedge_contains p.val
  rw [hexRead_wedge family p s hs]
  have hsum : (wedgeCoords s p.val).1+(wedgeCoords s p.val).2=L := by
    have hp := p.property
    unfold hexRegion at hp
    unfold hexInterior at h
    simp only [Set.mem_setOf_eq] at hp h
    change inWedge s p.val at hs
    generalize s=t at hs ⊢
    fin_cases t <;> simp [inWedge,wedgeCoords] at hs ⊢ <;> omega
  exact ((family s).property.2.2.2 _ hsum).trans (wedge_phase s p.val)

def rayPoint (s : Fin 6) (a b : ℤ) : HeightPoint :=
  ![(a,b),(-a,b+a),(-b-a,a),(-b,-a),(b,-a-b),(a+b,-b)] s

theorem rayPoint_coords (s : Fin 6) (a b : ℤ) : wedgeCoords s (rayPoint s a b)=(a,b) := by
  fin_cases s <;> simp [wedgeCoords,rayPoint]
  omega

theorem rayPoint_interior {L : ℕ} (s : Fin 6) (p : TriVertex L) (hp : p.val.1+p.val.2<(L:ℤ)) :
    rayPoint s p.val.1 p.val.2∈hexInterior L := by
  have h := p.property
  unfold triRegion hexInterior at *
  simp only [Set.mem_setOf_eq] at *
  fin_cases s <;> simp [rayPoint] <;> omega

theorem rayPoint_read {L : ℕ} {axes : TriAxes L} (family : Fin 6 → TrianglePatch L axes)
    (s : Fin 6) (p : TriVertex L) (h : rayPoint s p.val.1 p.val.2∈hexRegion L) :
    hexRead family ⟨_,h⟩=(family s).val p := by
  have he := rayPoint_coords s p.val.1 p.val.2
  have hp := p.property
  change 0≤p.val.1 ∧ 0≤p.val.2 ∧ p.val.1+p.val.2≤L at hp
  rw [hexRead_wedge family _ s (show inWedge s _ from by unfold inWedge; rw [he]; exact ⟨hp.1,hp.2.1⟩)]
  exact congrArg (family s).val (Subtype.ext he)

end Baxter.XYZ.Honeycomb

