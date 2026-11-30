/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZFace
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi

/-! The ordinary-cohomology row in §5, in coordinates for the two generator
labels and the three spin bits at each doubled white. -/

noncomputable section
namespace Baxter.XYZ.KoszulTensor

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Differential on a wedge of the two white generators, in the ordered
generator basis. The entries are the physical parity rows of the three spins. -/
def coefficient (z : ℂ) (p : Bool) (j : Triple) : ℂ :=
  if p then rows z false j else -(rows z true j)

def contract (z : ℂ) (X : Type) [AddCommGroup X] [Module ℂ X] :
    (Triple → X) →ₗ[ℂ] (Bool → X) :=
  LinearMap.pi (fun p => ∑ j, coefficient z p j • LinearMap.proj j)

theorem contract_apply (z : ℂ) (a : Triple → X) (p : Bool) :
    contract z X a p = ∑ j, coefficient z p j • a j := by
  simp [contract, LinearMap.sum_apply]

theorem map_contract (z : ℂ) (f : X →ₗ[ℂ] Y) (a : Triple → X) (p : Bool) :
    f (contract z X a p) = contract z Y (fun j => f (a j)) p := by
  simp [contract_apply]

/-- A section supported on two fixed physical spin words, with pivots ±1
for every z. It commutes with linear maps on all spectator factors. -/
def liftRows (b : Bool → X) (j : Triple) : X :=
  if j = (true,false,false) then -b false else
    if j = (false,true,true) then b true else 0

@[simp] theorem contract_liftRows (z : ℂ) (b : Bool → X) : contract z X (liftRows b) = b := by
  funext p
  cases p <;> simp [contract_apply, Fintype.sum_prod_type, liftRows, coefficient,
    rows, Bool.xor]

theorem map_liftRows (f : X →ₗ[ℂ] Y) (b : Bool → X) (j : Triple) :
    f (liftRows b j) = liftRows (fun p => f (b p)) j := by
  simp [liftRows, apply_ite f]

/-- The last three degrees of a chain complex, using homological grading. -/
structure Row where
  C₀ : ModuleCat ℂ
  C₁ : ModuleCat ℂ
  C₂ : ModuleCat ℂ
  d₁ : C₁ →ₗ[ℂ] C₀
  d₂ : C₂ →ₗ[ℂ] C₁
  d_sq : ∀ c, d₁ (d₂ c) = 0

def along {J : Type} (f : X →ₗ[ℂ] Y) : (J → X) →ₗ[ℂ] (J → Y) :=
  LinearMap.pi (fun j => f.comp (LinearMap.proj j))

@[simp] theorem along_apply {J : Type} (f : X →ₗ[ℂ] Y) (a : J → X) (j : J) :
    along f a j = f (a j) := rfl

/-- Tensor the row with a new white. Its single and doubled blocks have
respectively two generator labels and eight spin words. -/
def nextOne (z : ℂ) (A : Row) : ((Triple → A.C₀) × (Bool → A.C₁)) →ₗ[ℂ] (Bool → A.C₀) :=
  (contract z A.C₀).comp (LinearMap.fst ℂ _ _) + (along A.d₁).comp (LinearMap.snd ℂ _ _)

def nextTwo (z : ℂ) (A : Row) :
    ((Triple → A.C₁) × (Bool → A.C₂)) →ₗ[ℂ] ((Triple → A.C₀) × (Bool → A.C₁)) :=
  ((-(along A.d₁)).comp (LinearMap.fst ℂ _ _)).prod
    ((contract z A.C₁).comp (LinearMap.fst ℂ _ _) + (along A.d₂).comp (LinearMap.snd ℂ _ _))

theorem next_sq (z : ℂ) (A : Row) (c) : nextOne z A (nextTwo z A c) = 0 := by
  funext p
  simp [nextOne,nextTwo,A.d_sq,contract_apply]

def extend (z : ℂ) (A : Row) : Row where
  C₀ := ModuleCat.of ℂ (Bool → A.C₀)
  C₁ := ModuleCat.of ℂ ((Triple → A.C₀) × (Bool → A.C₁))
  C₂ := ModuleCat.of ℂ ((Triple → A.C₁) × (Bool → A.C₂))
  d₁ := nextOne z A
  d₂ := nextTwo z A
  d_sq := next_sq z A

theorem nextOne_onto (z : ℂ) (A : Row) : Function.Surjective (nextOne z A) := by
  intro b
  exact ⟨(liftRows b,0),by simp [nextOne]⟩

/-- A degree-one cycle is a two-double boundary as soon as the remaining
white factors have a surjective degree-one differential. -/
theorem next_exact (z : ℂ) (A : Row) (honto : Function.Surjective A.d₁) :
    LinearMap.range (nextTwo z A) = LinearMap.ker (nextOne z A) := by
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    exact next_sq z A c
  · rintro ⟨a,b⟩ h
    have cycle (p) : contract z A.C₀ a p + A.d₁ (b p) = 0 := congrFun h p
    choose c hc using fun j => honto (-a j)
    let y (p : Bool) := b p - contract z A.C₁ c p
    have hy (p) : A.d₁ (y p) = 0 := by
      have hh := cycle p
      simpa [y,hc,contract_apply,Finset.sum_neg_distrib,add_comm] using hh
    have hL (j) : A.d₁ (liftRows y j) = 0 := by
      rw [map_liftRows]
      simp [hy,liftRows]
    refine ⟨(c + liftRows y,0),Prod.ext ?_ ?_⟩
    · funext j
      simp [nextTwo, hc,hL]
    · funext p
      simp [nextTwo,y]

/-- Low degrees of the tensor of n physical two-term complexes. Recursion
orders the whites and gives the usual Koszul sign in nextTwo. -/
def physicalRow (z : ℂ) : ℕ → Row
  | 0 => {
      C₀ := ModuleCat.of ℂ ℂ
      C₁ := ModuleCat.of ℂ (Fin 0 → ℂ)
      C₂ := ModuleCat.of ℂ (Fin 0 → ℂ)
      d₁ := 0, d₂ := 0, d_sq := by simp }
  | n+1 => extend z (physicalRow z n)

theorem physical_onto (z : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (physicalRow z n).d₁ := by
  cases n with
  | zero => omega
  | succ n => exact nextOne_onto z (physicalRow z n)

theorem physical_exact (z : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    LinearMap.range (physicalRow z n).d₂ = LinearMap.ker (physicalRow z n).d₁ := by
  cases n with
  | zero => omega
  | succ n => exact next_exact z (physicalRow z n) (physical_onto z (by omega))

end Baxter.XYZ.KoszulTensor
