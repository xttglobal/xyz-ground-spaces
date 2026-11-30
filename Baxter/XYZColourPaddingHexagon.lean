/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingHeights

noncomputable section
namespace Baxter.XYZ.Honeycomb

abbrev HeightPoint := ℤ × ℤ

def heightAdjacent (p q : HeightPoint) : Prop :=
  p≠q ∧ -1≤p.1-q.1 ∧ p.1-q.1≤1 ∧ -1≤p.2-q.2 ∧ p.2-q.2≤1 ∧
    -1≤p.1+p.2-(q.1+q.2) ∧ p.1+p.2-(q.1+q.2)≤1

def heightPhase (p : HeightPoint) : Fin 4 := ⟨((p.1-p.2)%3).toNat,by omega⟩

def triRegion (L : ℕ) : Set HeightPoint := {p | 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2≤L}
abbrev TriVertex (L : ℕ) := ↥(triRegion L)

instance (L : ℕ) : Finite (TriVertex L) := by
  let f (v : TriVertex L) : Fin (L+1) × Fin (L+1) :=
    (⟨v.val.1.toNat,by have h := v.property; change 0≤_ ∧ 0≤_ ∧ _≤_ at h; omega⟩,
      ⟨v.val.2.toNat,by have h := v.property; change 0≤_ ∧ 0≤_ ∧ _≤_ at h; omega⟩)
  apply Finite.of_injective f
  intro a b e
  have ha := a.property
  have hb := b.property
  change 0≤_ ∧ 0≤_ ∧ _≤_ at ha hb
  have h₁ := congrArg (fun v : Fin (L+1) × Fin (L+1) => v.1.val) e
  have h₂ := congrArg (fun v : Fin (L+1) × Fin (L+1) => v.2.val) e
  change a.val.1.toNat=b.val.1.toNat at h₁
  change a.val.2.toNat=b.val.2.toNat at h₂
  exact Subtype.ext (Prod.ext (by omega) (by omega))

abbrev TriAxes (L : ℕ) := Bool → Fin (L+1) → Fin 4

def TrianglePatch (L : ℕ) (axes : TriAxes L) :=
  {f : TriVertex L → Fin 4 //
    (∀ p q,heightAdjacent p.val q.val → f p≠f q) ∧
    (∀ p : TriVertex L,∀ i : Fin (L+1),p.val=((i.val:ℤ),0) → f p=axes false i) ∧
    (∀ p : TriVertex L,∀ i : Fin (L+1),p.val=(0,(i.val:ℤ)) → f p=axes true i) ∧
    (∀ p : TriVertex L,p.val.1+p.val.2=L → f p=heightPhase p.val)}

instance trianglePatchFinite (L : ℕ) (axes : TriAxes L) : Finite (TrianglePatch L axes) := by
  unfold TrianglePatch
  infer_instance

def hexRegion (L : ℕ) : Set HeightPoint :=
  {p | -(L:ℤ)≤p.1 ∧ p.1≤L ∧ -(L:ℤ)≤p.2 ∧ p.2≤L ∧ -(L:ℤ)≤p.1+p.2 ∧ p.1+p.2≤L}

def wedgeCoords (s : Fin 6) (p : HeightPoint) : HeightPoint :=
  ![(p.1,p.2),(-p.1,p.1+p.2),(p.2,-p.1-p.2),(-p.2,-p.1),(-p.1-p.2,p.1),(p.1+p.2,-p.2)] s

def inWedge (s : Fin 6) (p : HeightPoint) : Prop :=
  0≤(wedgeCoords s p).1 ∧ 0≤(wedgeCoords s p).2

def wedge (p : HeightPoint) : Fin 6 :=
  if 0≤p.1 then (if 0≤p.2 then 0 else if 0≤p.1+p.2 then 5 else 4)
  else if p.2≤0 then 3 else if 0≤p.1+p.2 then 1 else 2

theorem wedge_contains (p : HeightPoint) : inWedge (wedge p) p := by
  unfold wedge
  split_ifs <;> simp [inWedge,wedgeCoords] <;> omega

theorem wedge_vertex {L : ℕ} (s : Fin 6) {p : HeightPoint} (hp : p∈hexRegion L) (hs : inWedge s p) :
    wedgeCoords s p∈triRegion L := by
  change _≤_ ∧ _≤_ ∧ _≤_ ∧ _≤_ ∧ _≤_ ∧ _≤_ at hp
  refine ⟨hs.1,hs.2,?_⟩
  fin_cases s <;> simp [wedgeCoords] <;> omega

private theorem same_wedge_image {p : HeightPoint} (s t : Fin 6) (hs : inWedge s p) (ht : inWedge t p)
    (ne : s≠t) :
    wedgeCoords s p=wedgeCoords t p ∧ ((wedgeCoords s p).1=0 ∨ (wedgeCoords s p).2=0) := by
  fin_cases s <;> fin_cases t <;> simp_all [inWedge,wedgeCoords,Prod.ext_iff] <;> omega

private theorem wedge_adjacent (s : Fin 6) {p q : HeightPoint} (h : heightAdjacent p q) :
    heightAdjacent (wedgeCoords s p) (wedgeCoords s q) := by
  unfold heightAdjacent at h ⊢
  simp only [ne_eq,Prod.ext_iff] at h ⊢
  fin_cases s <;> simp [wedgeCoords] <;> omega

private theorem common_wedge {p q : HeightPoint} (h : heightAdjacent p q) :
    ∃ s,inWedge s p ∧ inWedge s q := by
  let m : HeightPoint := (p.1+q.1,p.2+q.2)
  refine ⟨wedge m,?_⟩
  have pos := wedge_contains m
  generalize wedge m=s at pos ⊢
  unfold heightAdjacent at h
  fin_cases s <;> simp [inWedge,wedgeCoords,m] at pos ⊢ <;> omega

theorem wedge_phase (s : Fin 6) (p : HeightPoint) : heightPhase (wedgeCoords s p)=heightPhase p := by
  apply Fin.ext
  fin_cases s <;> simp [heightPhase,wedgeCoords] <;> omega

def hexRead {L : ℕ} {axes : TriAxes L} (family : Fin 6 → TrianglePatch L axes) (p : ↥(hexRegion L)) : Fin 4 :=
  (family (wedge p.val)).val ⟨_,wedge_vertex _ p.property (wedge_contains _)⟩

theorem hexRead_wedge {L : ℕ} {axes : TriAxes L} (family : Fin 6 → TrianglePatch L axes)
    (p : ↥(hexRegion L)) (s : Fin 6) (hs : inWedge s p.val) :
    hexRead family p=(family s).val ⟨_,wedge_vertex s p.property hs⟩ := by
  let t := wedge p.val
  have ht : inWedge t p.val := wedge_contains _
  by_cases h : t=s
  · subst s; rfl
  obtain ⟨e,eq⟩ := same_wedge_image t s ht hs h
  let u : TriVertex L := ⟨wedgeCoords t p.val,wedge_vertex _ p.property ht⟩
  change (family t).val u=_
  have vert : (⟨wedgeCoords s p.val,wedge_vertex _ p.property hs⟩ : TriVertex L)=u := Subtype.ext e.symm
  rw [vert]
  have k := u.property
  change 0≤u.val.1 ∧ 0≤u.val.2 ∧ u.val.1+u.val.2≤L at k
  change u.val.1=0 ∨ u.val.2=0 at eq
  rcases eq with hh|hh
  · let i : Fin (L+1) := ⟨u.val.2.toNat,by omega⟩
    have hu : u.val=(0,(i.val:ℤ)) := Prod.ext hh (by dsimp [i]; omega)
    rw [(family t).property.2.2.1 _ _ hu,(family s).property.2.2.1 _ _ hu]
  · let i : Fin (L+1) := ⟨u.val.1.toNat,by omega⟩
    have hu : u.val=((i.val:ℤ),0) := Prod.ext (by dsimp [i]; omega) hh
    rw [(family t).property.2.1 _ _ hu,(family s).property.2.1 _ _ hu]

theorem hexRead_proper {L : ℕ} {axes : TriAxes L} (family : Fin 6 → TrianglePatch L axes)
    (p q : ↥(hexRegion L)) (h : heightAdjacent p.val q.val) : hexRead family p≠hexRead family q := by
  obtain ⟨s,hs,ht⟩ := common_wedge h
  rw [hexRead_wedge family p s hs,hexRead_wedge family q s ht]
  exact (family s).property.1 _ _ (wedge_adjacent s h)

end Baxter.XYZ.Honeycomb

