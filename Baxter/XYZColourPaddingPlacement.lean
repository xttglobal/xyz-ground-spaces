/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingInsertion

noncomputable section
namespace Baxter.XYZ.Honeycomb

abbrev PackCentre (q r : ℕ) := Fin q × Fin r × Fin 3

def coarseCentre {q r : ℕ} (t : PackCentre q r) : HeightPoint :=
  (3*(t.1.val:ℤ)+t.2.2.val+1,3*(t.2.1.val:ℤ)+t.2.2.val+1)

def physicalCentre {q r : ℕ} (L : ℕ) (t : PackCentre q r) : HeightPoint :=
  ((L:ℤ)*(coarseCentre t).1,(L:ℤ)*(coarseCentre t).2)

private theorem close_centres {q r : ℕ} (a b : PackCentre q r)
    (h₁ : -2<(coarseCentre a).1-(coarseCentre b).1 ∧ (coarseCentre a).1-(coarseCentre b).1<2)
    (h₂ : -2<(coarseCentre a).2-(coarseCentre b).2 ∧ (coarseCentre a).2-(coarseCentre b).2<2)
    (h₃ : -2<((coarseCentre a).1+(coarseCentre a).2)-((coarseCentre b).1+(coarseCentre b).2) ∧
      ((coarseCentre a).1+(coarseCentre a).2)-((coarseCentre b).1+(coarseCentre b).2)<2) : a=b := by
  rcases a with ⟨i,j,a⟩
  rcases b with ⟨u,v,b⟩
  fin_cases a <;> fin_cases b <;> simp [coarseCentre,Prod.ext_iff,Fin.ext_iff] at h₁ h₂ h₃ ⊢ <;> omega

def rectangularPlacement {q r : ℕ} (L : ℕ) (hL : 0<L) : HexPlacement (PackCentre q r) L where
  centre := physicalCentre L
  separate := by
    intro a b p ha hb
    have hL' : (0:ℤ)<L := by exact_mod_cast hL
    change -(L:ℤ)<p.1-_ ∧ p.1-_<L ∧ -(L:ℤ)<p.2-_ ∧ p.2-_<L ∧
      -(L:ℤ)<(p.1-_)+(p.2-_) ∧ (p.1-_)+(p.2-_)<L at ha
    change -(L:ℤ)≤p.1-_ ∧ p.1-_≤L ∧ -(L:ℤ)≤p.2-_ ∧ p.2-_≤L ∧
      -(L:ℤ)≤(p.1-_)+(p.2-_) ∧ (p.1-_)+(p.2-_)≤L at hb
    dsimp only [physicalCentre] at ha hb
    have scaled (u v : ℤ) (h : -(2*(L:ℤ))<(L:ℤ)*u-(L:ℤ)*v ∧ (L:ℤ)*u-(L:ℤ)*v<2*L) :
        -2<u-v ∧ u-v<2 := by
      rw [←mul_sub] at h
      exact ⟨(mul_lt_mul_iff_right₀ hL').mp (by linarith [h.1]),(mul_lt_mul_iff_right₀ hL').mp (by linarith [h.2])⟩
    apply close_centres a b
    · apply scaled; omega
    · apply scaled; omega
    · apply scaled
      rw [mul_add,mul_add]
      omega

theorem packing_bounds {q r : ℕ} (L : ℕ) (t : PackCentre q r) {p : HeightPoint}
    (h : heightOffset p (physicalCentre L t)∈hexRegion L) :
    0≤p.1 ∧ p.1≤(3*q+1:ℕ)*L ∧ 0≤p.2 ∧ p.2≤(3*r+1:ℕ)*L := by
  have h₁ : 1≤(coarseCentre t).1 ∧ (coarseCentre t).1≤3*q := by
    simp only [coarseCentre]
    constructor <;> omega
  have h₂ : 1≤(coarseCentre t).2 ∧ (coarseCentre t).2≤3*r := by
    simp only [coarseCentre]
    constructor <;> omega
  change -(L:ℤ)<=(p.1-(L:ℤ)*_) ∧ (p.1-(L:ℤ)*_)≤L ∧ -(L:ℤ)≤(p.2-(L:ℤ)*_) ∧ (p.2-(L:ℤ)*_)≤L ∧ _ at h
  have z : (0:ℤ)≤L := Nat.cast_nonneg _
  have A := mul_le_mul_of_nonneg_left h₁.1 z
  have B := mul_le_mul_of_nonneg_left h₁.2 z
  have C := mul_le_mul_of_nonneg_left h₂.1 z
  have D := mul_le_mul_of_nonneg_left h₂.2 z
  push_cast
  constructor
  · linarith
  · constructor
    · nlinarith
    · constructor <;> nlinarith

theorem centre_phase {q r : ℕ} (L : ℕ) (t : PackCentre q r) (p : HeightPoint) :
    heightPhase (heightOffset p (physicalCentre L t))=heightPhase p := by
  apply Fin.ext
  unfold heightPhase heightOffset physicalCentre coarseCentre
  simp only
  apply congrArg Int.toNat
  have eq : p.1-(L:ℤ)*(3*t.1.val+t.2.2.val+1)-(p.2-(L:ℤ)*(3*t.2.1.val+t.2.2.val+1))=
      p.1-p.2+3*((L:ℤ)*(t.2.1.val-t.1.val)) := by ring
  rw [eq,Int.add_emod]
  simp

end Baxter.XYZ.Honeycomb

