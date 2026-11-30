/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTriangularBonds
import Baxter.XYZTriangularFinite
import Baxter.XYZMatchingGeometry
import Baxter.XYZExchangeUnits

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

def kagomeBondSum (x y : ℕ) [NeZero x] [NeZero y] (Jx Jy Jz : ℂ) :=
  ∑ v : Cell x y × Bool, ∑ d : Fin 3, bondAt Jx Jy Jz (honeycombFace v d) (honeycombFace v (d+1))

theorem kagomeH_bonds (x y : ℕ) [NeZero x] [NeZero y] (z : ℝ) :
    kagomeH x y z = kagomeBondSum x y (1+z) (1-z) (((z:ℂ)^2-1)/2) := by
  simp only [kagomeH,faceSum,h,kagomeBondSum,face_is_sum_of_bonds,Fin.sum_univ_three]
  rfl

private theorem common_face {x y : ℕ} [Fact (1<x)] [Fact (1<y)] (u v : Cell x y × Bool)
    (i j k l : Fin 3) (hk : k ≠ l) (h₁ : honeycombFace u i=honeycombFace v k)
    (h₂ : honeycombFace u j=honeycombFace v l) : u=v := by
  have hik : i=k := congrArg Prod.snd h₁
  have hjl : j=l := congrArg Prod.snd h₂
  subst i; subst j
  rcases u with ⟨u,b⟩; rcases v with ⟨v,c⟩
  cases b <;> cases c
  · exact congrArg (·,false) (congrArg Prod.fst h₁)
  · have h₁' : u = Honeycomb.blackAt v k := congrArg Prod.fst h₁
    have h₂' : u = Honeycomb.blackAt v l := congrArg Prod.fst h₂
    exact (hk (Honeycomb.blackAt_injective v (h₁'.symm.trans h₂'))).elim
  · have h₁' : Honeycomb.blackAt u k = v := congrArg Prod.fst h₁
    have h₂' : Honeycomb.blackAt u l = v := congrArg Prod.fst h₂
    exact (hk (Honeycomb.blackAt_injective u (h₁'.trans h₂'.symm))).elim
  · apply congrArg (·,true)
    simpa only [Honeycomb.white_inverse] using congrArg whiteEnd h₁

/-- The three bonds around each vertex count each unordered neighbouring
edge-pair of the line graph exactly once, including periods equal to two. -/
theorem kagome_bonds_unique (x y : ℕ) (hx : 2≤x) (hy : 2≤y) :
    Function.Injective (fun v : (Cell x y × Bool) × Fin 3 =>
      s(honeycombFace v.1 v.2,honeycombFace v.1 (v.2+1))) := by
  letI : Fact (1<x) := ⟨hx⟩; letI : Fact (1<y) := ⟨hy⟩
  rintro ⟨u,i⟩ ⟨v,k⟩ he
  have hk : ∀ k : Fin 3, k ≠ k+1 := by decide
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hh : i=k := congrArg (fun e : Edge x y => e.2) h₁
    exact Prod.ext (common_face u v _ _ _ _ (hk k) h₁ h₂) hh
  · have h₃ : i = k+1 := congrArg Prod.snd h₁
    have h₄ : i+1 = k := congrArg Prod.snd h₂
    exact (show ∀ a b : Fin 3, a=b+1 → a+1=b → False by decide) i k h₃ h₄ |>.elim

theorem scale_bond {A : Type*} (a b : A) (g X Y Z : ℂ) :
    bondAt (g*X) (g*Y) (g*Z) a b = g • bondAt X Y Z a b := by
  classical
  ext s t
  by_cases he : agreeOff a b s t <;> simp [bondAt,he,bond]
  ring

private theorem scale_spin {A : Type*} (a b : A) (k : ℕ) (g X Y Z : ℂ) :
    spinBond (g*X) (g*Y) (g*Z) k a b = g • spinBond X Y Z k a b := by
  simp only [spinBond,scale_bond,Finset.smul_sum]

theorem triangular_scaled_bonds {x y k : ℕ} [NeZero x] [NeZero y]
    (hx : 3∣x) (hy : 3∣y) (hk : 0<k) (z : ℝ) (g : ℂ) :
    triangularBondSum (x:=x) (y:=y) k (g*(1+z)) (g*(1-z)) (g*(((z:ℂ)^2-1)/2)) =
      g • triangularH hx hy k z := by
  rw [triangularH_bonds hx hy hk]
  simp only [triangularBondSum,scale_spin,Finset.smul_sum,smul_add]

theorem triangular_original_units {x y k : ℕ} [NeZero x] [NeZero y]
    (hx : 3∣x) (hy : 3∣y) (hk : 0<k) (g z : ℝ) (hg : 0<g) (hz : 0<z) (hz' : z<1) :
    let X : ℂ := g*(1+z)
    let Y : ℂ := g*(1-z)
    let Z : ℂ := g*((z^2-1)/2)
    let H := triangularBondSum (x:=x) (y:=y) k X Y Z
    let E : ℂ := -(x*y:ℂ)*((k:ℂ)/2)^2*(X+Y+Z)
    (H-E • 1).PosSemidef ∧
    symmetricSpace (Cell x y) k ⊓ energySpace H E = triangularPhaseSpan hx hy k z ∧
    Module.finrank ℂ ↥(symmetricSpace (Cell x y) k ⊓ energySpace H E) = 2*k*(x*y) := by
  dsimp only
  have HM : triangularBondSum (x:=x) (y:=y) k ((g:ℂ)*(1+z)) (g*(1-z)) (g*(((z:ℂ)^2-1)/2)) =
      (g:ℂ) • triangularH hx hy k z := by
    exact triangular_scaled_bonds hx hy hk z (g:ℂ)
  have HE : -(x*y:ℂ)*((k:ℂ)/2)^2*((g:ℂ)*(1+z)+g*(1-z)+g*(((z:ℂ)^2-1)/2)) =
      (g:ℂ)*triangularEnergy x y k z := by unfold triangularEnergy exchangeSum; ring
  rw [HM,HE]
  have hs : (g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have HEq : energySpace ((g:ℂ) • triangularH hx hy k z) (g*triangularEnergy x y k z) =
      energySpace (triangularH hx hy k z) (triangularEnergy x y k z) := by
    ext v
    simp only [mem_energySpace,smul_mulVec,← smul_smul]
    exact smul_right_injective _ hs |>.eq_iff
  rw [HEq,← smul_smul,← smul_sub]
  exact ⟨(triangular_ground_energy hx hy hk z hz.le).1.smul (Complex.zero_le_real.mpr hg.le),
    triangular_finite x y hx hy k hk z hz hz'⟩

theorem kagome_scaled_bonds (x y : ℕ) [NeZero x] [NeZero y] (z : ℝ) (g : ℂ) :
    kagomeBondSum x y (g*(1+z)) (g*(1-z)) (g*(((z:ℂ)^2-1)/2)) = g • kagomeH x y z := by
  rw [kagomeH_bonds]
  simp only [kagomeBondSum,scale_bond,Finset.smul_sum]

theorem kagome_original_energy (x y : ℕ) [NeZero x] [NeZero y] (g z : ℝ) (hg : 0<g)
    (hz : 0≤z) :
    let X : ℂ := g*(1+z)
    let Y : ℂ := g*(1-z)
    let Z : ℂ := g*((z^2-1)/2)
    let H := kagomeBondSum x y X Y Z
    let E : ℂ := -(x*y:ℂ)/2*(X+Y+Z)
    (H-E • 1).PosSemidef ∧ ∃ v ≠ (0 : Word (Edge x y) → ℂ), H *ᵥ v=E • v := by
  dsimp only
  have HM : kagomeBondSum x y ((g:ℂ)*(1+z)) (g*(1-z)) (g*(((z:ℂ)^2-1)/2)) =
      (g:ℂ) • kagomeH x y z := kagome_scaled_bonds x y z g
  have HE : -(x*y:ℂ)/2*((g:ℂ)*(1+z)+g*(1-z)+g*(((z:ℂ)^2-1)/2)) =
      (g:ℂ)*kagomeEnergy x y z := by unfold kagomeEnergy exchangeSum; ring
  rw [HM,HE,← smul_smul,← smul_sub]
  obtain ⟨hP,v,hv,hv'⟩ := kagome_ground_energy x y z hz
  exact ⟨hP.smul (Complex.zero_le_real.mpr hg.le),v,hv,by rw [smul_mulVec,hv',smul_smul]⟩

end Baxter.XYZ
