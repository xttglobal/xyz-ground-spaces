/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZLattices
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

noncomputable section
open Matrix
namespace Baxter.XYZ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def energySpace (H : Matrix ι ι ℂ) (E : ℂ) : Submodule ℂ (ι → ℂ) :=
  LinearMap.ker (H - E • 1).mulVecLin

theorem mem_energySpace (H : Matrix ι ι ℂ) (E : ℂ) (v : ι → ℂ) :
    v ∈ energySpace H E ↔ H *ᵥ v = E • v := by
  simp [energySpace, sub_eq_zero]

def symmetricSpace (ι : Type*) (k : ℕ) : Submodule ℂ (Word (ι × Fin k) → ℂ) where
  carrier := {v | OnsiteSymmetric v}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} hv hw π s => congrArg₂ (· + ·) (hv π s) (hw π s)
  smul_mem' := fun r _ hv π s => congrArg (r * ·) (hv π s)

def triangularGround {x y : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (k : ℕ) (z : ℝ) : Submodule ℂ (Word (Cell x y × Fin k) → ℂ) :=
  symmetricSpace _ _ ⊓ energySpace (triangularH hx hy k z) (triangularEnergy x y k z)

def triangularPhaseSpan {x y : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (k : ℕ) (z : ℝ) : Submodule ℂ (Word (Cell x y × Fin k) → ℂ) :=
  Submodule.span ℂ {v | ∃ a : Fin 3 → Spinor, Phase z (a 0) (a 1) (a 2) ∧
    v = productVector (a ∘ triColour hx hy ∘ Prod.fst)}

theorem triangular_span_le_ground {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (hk : 0 < k) (z : ℝ) : triangularPhaseSpan hx hy k z ≤ triangularGround hx hy k z := by
  apply Submodule.span_le.mpr
  rintro v ⟨a,ha,rfl⟩
  exact ⟨coherent_symmetric k (a ∘ triColour hx hy),
    (mem_energySpace _ _ _).mpr (triangular_products hx hy hk z a ha)⟩

def kagomeGround (x y : ℕ) [NeZero x] [NeZero y] (z : ℝ) :=
  energySpace (kagomeH x y z) (kagomeEnergy x y z)

def kagomePhaseSpan (x y : ℕ) [NeZero x] [NeZero y] (z : ℝ) :
    Submodule ℂ (Word (Edge x y) → ℂ) :=
  Submodule.span ℂ {v | ∃ (c : Edge x y → Fin 3) (a : Fin 3 → Spinor),
    Proper c ∧ Phase z (a 0) (a 1) (a 2) ∧ v = productVector (a ∘ c)}

theorem kagome_span_le_ground (x y : ℕ) [NeZero x] [NeZero y] (z : ℝ) :
    kagomePhaseSpan x y z ≤ kagomeGround x y z := by
  apply Submodule.span_le.mpr
  rintro v ⟨c,a,hc,ha,rfl⟩
  exact (mem_energySpace _ _ _).mpr (kagome_products z c hc a ha)

abbrev Colouring (x y : ℕ) := {c : Edge x y → Fin 3 // Proper c}

abbrev Matching (x y : ℕ) := {M : Finset (Edge x y) //
  ∀ v : Cell x y × Bool, ∃! d : Fin 3, honeycombFace v d ∈ M}

def whiteEnd {x y : ℕ} (e : Edge x y) : Cell x y :=
  ![e.1,(e.1.1-1,e.1.2),(e.1.1,e.1.2-1)] e.2

def complementGraph {x y : ℕ} (M : Matching x y) : SimpleGraph (Cell x y × Bool) where
  Adj u v := ∃ e : Edge x y, e ∉ M.val ∧
    ((u = (e.1,false) ∧ v = (whiteEnd e,true)) ∨ (v = (e.1,false) ∧ u = (whiteEnd e,true)))
  symm := ⟨fun _ _ ⟨e,he,h⟩ => ⟨e,he,h.symm⟩⟩
  loopless := ⟨by rintro u ⟨e,_,h|h⟩ <;> obtain ⟨h₁,h₂⟩ := h <;> exact Bool.false_ne_true (congrArg Prod.snd (h₁.symm.trans h₂))⟩

/-- Number of components of the degree-two spanning graph left by deleting M. -/
def cycleCount {x y : ℕ} (M : Matching x y) := Nat.card (complementGraph M).ConnectedComponent

/-- The finite span and dimension assertions of Theorem 2 in rescaled units. -/
def TriangularClassification : Prop :=
  ∀ (x y : ℕ) [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y) (k : ℕ), 0 < k →
  ∀ z : ℝ, 0 < z → z < 1 →
    triangularGround hx hy k z = triangularPhaseSpan hx hy k z ∧
    Module.finrank ℂ (triangularGround hx hy k z) = 2*k*(x*y)

/-- The span and both labelled counting assertions of Theorem 1.
Use integers in the signed dimension formula. -/
def KagomeClassification : Prop := by
  classical
  exact ∀ (x y : ℕ) [NeZero x] [NeZero y], 2 ≤ x → 2 ≤ y →
    ∀ z : ℝ, 0 < z → z < 1 →
      kagomeGround x y z = kagomePhaseSpan x y z ∧
      (Module.finrank ℂ (kagomeGround x y z) : ℤ) =
        ((x*y : ℤ)+1) * Nat.card (Colouring x y) -
          ∑ M : Matching x y, (cycleCount M : ℤ) * 2 ^ cycleCount M ∧
      Nat.card (Colouring x y) = ∑ M : Matching x y, 2 ^ cycleCount M

end Baxter.XYZ
