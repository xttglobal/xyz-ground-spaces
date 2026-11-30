/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZVolume
import Mathlib.Data.ZMod.Basic

noncomputable section
set_option maxHeartbeats 800000
open Matrix
open scoped ComplexOrder

namespace Baxter.XYZ

abbrev Cell (x y : ℕ) := ZMod x × ZMod y
abbrev Edge (x y : ℕ) := Cell x y × Fin 3

/-- The second index records the direction from the black endpoint. At a white
vertex the black endpoints are in the cell itself and its two positive neighbours. -/
def honeycombFace {x y : ℕ} (v : Cell x y × Bool) : Face (Edge x y) :=
  ⟨fun d => ((if v.2 then ![v.1,(v.1.1+1,v.1.2),(v.1.1,v.1.2+1)] d else v.1), d),
   fun _ _ he => congrArg Prod.snd he⟩

def Proper {x y : ℕ} (c : Edge x y → Fin 3) : Prop :=
  ∀ v, Function.Injective (fun j => c (honeycombFace v j))

/-- Site colour `x - y mod 3` on the triangular torus of Theorem 2. -/
def triColour {x y : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (u : Cell x y) : ZMod 3 :=
  ZMod.castHom hx (ZMod 3) u.1 - ZMod.castHom hy (ZMod 3) u.2

def triSites {x y : ℕ} (v : Cell x y × Bool) : Fin 3 → Cell x y :=
  let d : ℤ := if v.2 then -1 else 1
  ![v.1, (v.1.1 + d,v.1.2), (v.1.1,v.1.2 + d)]

private def faceColours (q : ZMod 3) (p : Bool) : Fin 3 → ZMod 3 :=
  let d := if p then -1 else 1
  ![q, q+d, q-d]

private theorem faceColours_injective : ∀ q p, Function.Injective (faceColours q p) := by decide

theorem triangular_colours {x y : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (v : Cell x y × Bool) :
    Function.Injective (triColour hx hy ∘ triSites v) := by
  have H : triColour hx hy ∘ triSites v = faceColours (triColour hx hy v.1) v.2 := by
    rcases v with ⟨⟨a,b⟩,p⟩
    funext j
    cases p <;> fin_cases j <;>
      simp [triColour, triSites, faceColours, Matrix.cons_val, -ZMod.castHom_apply] <;> ring
  exact H ▸ faceColours_injective _ _

def triangularFace {x y : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (v : Cell x y × Bool) : Face (Cell x y) :=
  ⟨triSites v, (triangular_colours hx hy v).of_comp⟩

theorem phase_permute (z : ℂ) (a : Fin 3 → Spinor) (hp : Phase z (a 0) (a 1) (a 2))
    (j : Fin 3 → Fin 3) (hj : Function.Injective j) : Phase z (a (j 0)) (a (j 1)) (a (j 2)) := by
  have h01 := hj.ne (by decide : (0:Fin 3) ≠ 1)
  have h12 := hj.ne (by decide : (1:Fin 3) ≠ 2)
  have h02 := hj.ne (by decide : (0:Fin 3) ≠ 2)
  obtain ⟨hf,hg⟩ := hp
  generalize ha : j 0 = i at *
  generalize hb : j 1 = k at *
  generalize hc : j 2 = l at *
  fin_cases i <;> fin_cases k <;> fin_cases l <;> first | contradiction |
    exact ⟨by convert hf using 1; unfold F; ring!,
           by convert hg using 1; unfold G; ring!⟩

/-- Rescaled physical Hamiltonian of the spin-half honeycomb line graph. -/
def kagomeH (x y : ℕ) [NeZero x] [NeZero y] (z : ℝ) :
    Matrix (Word (Edge x y)) (Word (Edge x y)) ℂ := faceSum z honeycombFace

def exchangeSum (z : ℝ) : ℂ := (1+z) + (1-z) + (((z:ℂ)^2-1)/2)

def kagomeEnergy (x y : ℕ) (z : ℝ) : ℂ := -(x*y : ℂ)/2 * exchangeSum z

private theorem kagome_energy_eq (x y : ℕ) [NeZero x] [NeZero y] (z : ℝ) :
    kagomeEnergy x y z = (Fintype.card (Cell x y × Bool) : ℂ) * e z := by
  simp [kagomeEnergy, exchangeSum, e, XYZTriangle.energy, Fintype.card_prod, ZMod.card]
  ring

theorem kagome_products {x y : ℕ} [NeZero x] [NeZero y] (z : ℝ)
    (c : Edge x y → Fin 3) (hc : Proper c) (a : Fin 3 → Spinor)
    (ha : Phase z (a 0) (a 1) (a 2)) :
    kagomeH x y z *ᵥ productVector (a ∘ c) = kagomeEnergy x y z • productVector (a ∘ c) := by
  rw [kagome_energy_eq]
  exact product_at_volume_energy z (honeycombFace (x := x) (y := y)) (a ∘ c)
    (fun t => phase_permute z a ha (fun j => c (honeycombFace t j)) (hc t))

private def explicitPhase (z : ℝ) : Fin 3 → Spinor :=
  ![slope 0, slope (Real.sqrt z), slope (-Real.sqrt z)]

private theorem witness_nonzero {ι : Type*} [Fintype ι] (z : ℝ) (c : ι → Fin 3) :
    productVector (explicitPhase z ∘ c) ≠ 0 := by
  intro h
  have hv := congrFun h (fun _ => false)
  have hz (i : ι) : explicitPhase z (c i) false = 1 := by
    generalize c i = j
    fin_cases j <;> rfl
  simp [productVector, hz] at hv

/-- Both the variational lower bound and a nonzero eigenvector attaining it.
The black-edge direction is a proper colouring on every allowed rectangle. -/
theorem kagome_ground_energy (x y : ℕ) [NeZero x] [NeZero y] (z : ℝ) (hz : 0 ≤ z) :
    (kagomeH x y z - kagomeEnergy x y z • 1).PosSemidef ∧
    ∃ v ≠ (0 : Word (Edge x y) → ℂ), kagomeH x y z *ᵥ v = kagomeEnergy x y z • v := by
  constructor
  · rw [kagome_energy_eq]
    exact volume_posSemidef _ _
  · exact ⟨_, witness_nonzero z Prod.snd, kagome_products z Prod.snd
      (fun _ _ _ he => he) (explicitPhase z) (phase_exists z hz)⟩

/-- Each spin k/2 is represented on k constituents. Select one constituent
in each of the three sites of the face. -/
def constituentFace {ι : Type*} {k : ℕ} (f : Face ι) (p : Fin 3 → Fin k) : Face (ι × Fin k) :=
  ⟨fun i => (f i,p i), fun _ _ he => f.injective (congrArg Prod.fst he)⟩

def triangularConstituents {x y k : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y)
    (v : (Cell x y × Bool) × (Fin 3 → Fin k)) : Face (Cell x y × Fin k) :=
  constituentFace (triangularFace hx hy v.1) v.2

def triangularH {x y : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (k : ℕ) (z : ℝ) : Matrix (Word (Cell x y × Fin k)) (Word (Cell x y × Fin k)) ℂ :=
  (1/(2*k) : ℂ) • faceSum z (triangularConstituents hx hy)

def triangularEnergy (x y k : ℕ) (z : ℝ) : ℂ := -(x*y : ℂ) * ((k:ℂ)/2)^2 * exchangeSum z

/-- Membership in the tensor product of the on-site symmetric spin spaces. -/
def OnsiteSymmetric {ι : Type*} {k : ℕ} (v : Word (ι × Fin k) → ℂ) : Prop :=
  ∀ (π : ι → Equiv.Perm (Fin k)) s, v (fun i => s (i.1,π i.1 i.2)) = v s

theorem coherent_symmetric {ι : Type*} [Fintype ι] (k : ℕ) (u : ι → Spinor) :
    OnsiteSymmetric (k := k) (productVector (u ∘ Prod.fst)) := by
  intro π s
  simp only [productVector, Fintype.prod_prod_type, Function.comp_apply]
  exact Finset.prod_congr rfl fun i _ => Equiv.prod_comp (π i) (fun j => u i (s (i,j)))

theorem triangular_energy_eq {x y k : ℕ} [NeZero x] [NeZero y] (hk : 0 < k) (z : ℝ) :
    triangularEnergy x y k z = (1/(2*k) : ℂ) *
      ((Fintype.card ((Cell x y × Bool) × (Fin 3 → Fin k)) : ℂ) * e z) := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [triangularEnergy, exchangeSum, e, XYZTriangle.energy, Fintype.card_prod, ZMod.card]
  field_simp
  ring

theorem triangular_products {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (hk : 0 < k) (z : ℝ) (a : Fin 3 → Spinor) (ha : Phase z (a 0) (a 1) (a 2)) :
    let u := a ∘ triColour hx hy ∘ Prod.fst (β := Fin k)
    triangularH hx hy k z *ᵥ productVector u = triangularEnergy x y k z • productVector u := by
  dsimp only
  rw [triangularH, smul_mulVec, triangular_energy_eq hk, ← smul_smul]
  apply congrArg
  apply product_at_volume_energy z (triangularConstituents hx hy) (a ∘ triColour hx hy ∘ Prod.fst)
  intro t
  exact phase_permute z a ha (triColour hx hy ∘ triSites t.1) (triangular_colours hx hy t.1)

theorem triangular_ground_energy {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (hk : 0 < k) (z : ℝ) (hz : 0 ≤ z) :
    (triangularH hx hy k z - triangularEnergy x y k z • 1).PosSemidef ∧
    ∃ v ≠ (0 : Word (Cell x y × Fin k) → ℂ), OnsiteSymmetric v ∧
      triangularH hx hy k z *ᵥ v = triangularEnergy x y k z • v := by
  constructor
  · rw [triangularH, triangular_energy_eq hk, ← smul_smul, ← smul_sub]
    apply (volume_posSemidef _ _).smul
    have hr : (0:ℝ) ≤ 1/(2*k) := by positivity
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] using Complex.zero_le_real.mpr hr
  · exact ⟨_, witness_nonzero z (triColour hx hy ∘ Prod.fst),
      coherent_symmetric k (explicitPhase z ∘ triColour hx hy),
      triangular_products hx hy hk z (explicitPhase z) (phase_exists z hz)⟩

end Baxter.XYZ
