/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingTiles
import Baxter.XYZColourPaddingHexagon

noncomputable section
namespace Baxter.XYZ.Honeycomb

abbrev TriangleBank (L : ℕ) := Σ axes : TriAxes L,TrianglePatch L axes

private theorem triple_edges {a b c : Fin 4} (h : Function.Injective ![a,b,c]) : a≠b ∧ a≠c ∧ b≠c :=
  ⟨fun e => (by decide : (0:Fin 3)≠1) (h (a₁:=0) (a₂:=1) e),
   fun e => (by decide : (0:Fin 3)≠2) (h (a₁:=0) (a₂:=2) e),
   fun e => (by decide : (1:Fin 3)≠2) (h (a₁:=1) (a₂:=2) e)⟩

private theorem grid_ne (H : ℕ → ℕ → Fin 4)
    (p : ∀ i j,Function.Injective ![H i j,H (i+1) j,H i (j+1)])
    {i j u v : ℕ} (h : heightAdjacent ((i:ℤ),(j:ℤ)) ((u:ℤ),(v:ℤ))) : H i j≠H u v := by
  have e : (u=i+1 ∧ v=j) ∨ (u=i ∧ v=j+1) ∨ (i=u+1 ∧ v=j+1) ∨
      (i=u+1 ∧ j=v) ∨ (i=u ∧ j=v+1) ∨ (u=i+1 ∧ j=v+1) := by
    unfold heightAdjacent at h
    simp only [ne_eq,Prod.mk.injEq,Nat.cast_inj] at h
    omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first | exact (triple_edges (p _ _)).1 | exact (triple_edges (p _ _)).2.1 |
    exact (triple_edges (p _ _)).2.2 | exact (triple_edges (p _ _)).1.symm |
    exact (triple_edges (p _ _)).2.1.symm | exact (triple_edges (p _ _)).2.2.symm

def squareSite (L : ℕ) (upper : Bool) (u : HeightPoint) : HeightPoint :=
  if upper then ((L:ℤ)-u.1,u.1+u.2) else (u.2,(L:ℤ)-u.1-u.2)

theorem squareSite_bounds (L : ℕ) (b : Bool) (u : TriVertex L) :
    0≤(squareSite L b u.val).1 ∧ (squareSite L b u.val).1≤L ∧
    0≤(squareSite L b u.val).2 ∧ (squareSite L b u.val).2≤L := by
  have hu := u.property
  change 0≤_ ∧ 0≤_ ∧ _≤_ at hu
  cases b <;> simp [squareSite] <;> omega

private theorem squareSite_adj (L : ℕ) (b : Bool) {p q : HeightPoint} (h : heightAdjacent p q) :
    heightAdjacent (squareSite L b p) (squareSite L b q) := by
  unfold heightAdjacent at h ⊢
  simp only [ne_eq,Prod.ext_iff] at h
  cases b <;> simp [squareSite,Prod.ext_iff] <;> omega

def triangleBankOf (L : ℕ) (f : TriVertex L → Fin 4) (proper : ∀ p q,heightAdjacent p.val q.val → f p≠f q)
    (crystal : ∀ p : TriVertex L,p.val.1+p.val.2=L → f p=heightPhase p.val) : TriangleBank L := by
  let axis (b : Bool) (i : Fin (L+1)) : TriVertex L := if b then
    ⟨(0,(i.val:ℤ)),by change 0≤(0:ℤ) ∧ 0≤(i:ℤ) ∧ 0+(i:ℤ)≤L; omega⟩ else
    ⟨((i.val:ℤ),0),by change 0≤(i:ℤ) ∧ 0≤(0:ℤ) ∧ (i:ℤ)+0≤L; omega⟩
  exact ⟨fun b i => f (axis b i),⟨f,proper,fun p i h => congrArg f (Subtype.ext h),
    fun p i h => congrArg f (Subtype.ext h),crystal⟩⟩

def triangleRead (L : ℕ) (H : ℕ → ℕ → Fin 4) (top : Fin 4) (b : Bool) (p : TriVertex L) : Fin 4 :=
  let q := squareSite L b p.val
  if b then heightTranslate top (H q.1.toNat q.2.toNat) else H q.1.toNat q.2.toNat

theorem square_triangle_bank (L : ℕ) (hL : 3∣L) (H : ℕ → ℕ → Fin 4) (top : Fin 4)
    (proper : ∀ i j,Function.Injective ![H i j,H (i+1) j,H i (j+1)])
    (bottom : ∀ i,H i 0=shortPhase i) (high : ∀ i,H i L=heightTranslate top (shortPhase i)) (b : Bool) :
    ∃ P : TriangleBank L,P.2.val=triangleRead L H top b := by
  let F := triangleRead L H top b
  refine ⟨triangleBankOf L F ?_ ?_,rfl⟩
  · intro p q h
    have h' := squareSite_adj L b h
    have g := squareSite_bounds L b p
    have k := squareSite_bounds L b q
    have diff : H (squareSite L b p.val).1.toNat (squareSite L b p.val).2.toNat ≠
        H (squareSite L b q.val).1.toNat (squareSite L b q.val).2.toNat := by
      apply grid_ne H proper
      simpa only [Int.toNat_of_nonneg g.1,Int.toNat_of_nonneg g.2.2.1,Int.toNat_of_nonneg k.1,Int.toNat_of_nonneg k.2.2.1] using h'
    cases b
    · exact diff
    · exact fun eq => diff (heightTranslate_inj top eq)
  · intro p hp
    have g := p.property
    change 0≤p.val.1 ∧ 0≤p.val.2 ∧ p.val.1+p.val.2≤L at g
    have phase : shortPhase p.val.2.toNat=heightPhase p.val := by
      obtain ⟨k,hk⟩ := hL
      apply Fin.ext
      change p.val.2.toNat%3=((p.val.1-p.val.2)%3).toNat
      omega
    cases b
    · simpa [F,triangleRead,squareSite,show (L:ℤ)-p.val.1-p.val.2=0 by omega,bottom] using phase
    · simpa [F,triangleRead,squareSite,show (L:ℤ)-p.val.1=p.val.2 by omega,hp,high,heightTranslate_inv] using phase

theorem triangle_reads_detect {L : ℕ} (H G : ℕ → ℕ → Fin 4) (top : Fin 4)
    (eq : ∀ b,triangleRead L H top b=triangleRead L G top b)
    (i : ℕ) (hi : i≤L) (j : ℕ) (hj : j≤L) : H i j=G i j := by
  by_cases side : i+j≤L
  · let p : TriVertex L := ⟨((L:ℤ)-i-j,(i:ℤ)),by change 0≤_ ∧ 0≤_ ∧ _≤_; omega⟩
    have h := congrFun (eq false) p
    simpa [triangleRead,squareSite,p,show (L:ℤ)-(L-i-j)-i=j by ring] using h
  · let p : TriVertex L := ⟨((L:ℤ)-i,(i:ℤ)+j-L),by change 0≤_ ∧ 0≤_ ∧ _≤_; omega⟩
    have h := heightTranslate_inj top (congrFun (eq true) p)
    simpa [triangleRead,squareSite,p,show (L:ℤ)-i+(i+j-L)=j by ring] using h

end Baxter.XYZ.Honeycomb

