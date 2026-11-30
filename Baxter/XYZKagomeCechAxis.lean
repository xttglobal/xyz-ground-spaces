/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic

/-! Laurent-monomial blocks of the product two-chart Čech complex.
In one coordinate, the two chart terms occur in degree zero and the
overlap term in degree one. -/
noncomputable section
namespace Baxter.XYZ.Cech

structure Axis where
  twist : ℤ
  exponent : ℤ
  deriving DecidableEq

def Axis.dual (a : Axis) : Axis := ⟨-2-a.twist,-1-a.exponent⟩

@[simp] theorem Axis.dual_dual (a : Axis) : a.dual.dual = a := by
  cases a
  simp [Axis.dual]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def chartBlock (a : Axis) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (V × V × V) where
  carrier := {x | (a.exponent < 0 → x.1 = 0) ∧ (a.twist < a.exponent → x.2.1 = 0)}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨hx,hy⟩ ⟨hx',hy'⟩; exact ⟨fun h => by simp [hx h,hx' h],fun h => by simp [hy h,hy' h]⟩
  smul_mem' := by rintro r v ⟨hl,hr⟩; exact ⟨fun h => by simp [hl h],fun h => by simp [hr h]⟩

/-- The differential of a new chart coordinate tensored with the rest of
the cube. The minus on the overlap is the cochain tensor sign. -/
def blockD (a : Axis) (D : V →ₗ[ℂ] V) : chartBlock a V →ₗ[ℂ] chartBlock a V where
  toFun x := ⟨(D x.val.1,D x.val.2.1,x.val.2.1-x.val.1-D x.val.2.2),
    fun h => by simp [x.property.1 h],fun h => by simp [x.property.2 h]⟩
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext (map_add D _ _) (Prod.ext (map_add D _ _)
      (by change (_+_)-(_+_)-D (_+_) = (_-_-_) + (_-_-_); rw [map_add]; abel))
  map_smul' r y := by apply Subtype.ext; apply Prod.ext <;> simp [smul_sub]

def blockSign (a : Axis) (S : V →ₗ[ℂ] V) : chartBlock a V →ₗ[ℂ] chartBlock a V where
  toFun x := ⟨(S x.val.1,S x.val.2.1,-S x.val.2.2),
    fun h => by simp [x.property.1 h],fun h => by simp [x.property.2 h]⟩
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext (map_add S _ _) (Prod.ext (map_add S _ _)
      (by change -S (_+_)= -S _ + -S _; rw [map_add]; abel))
  map_smul' r x := by
    apply Subtype.ext
    exact Prod.ext (map_smul S _ _) (Prod.ext (map_smul S _ _)
      (by change -S (r • _) = r • (-S _); rw [map_smul,smul_neg]))

structure DifferentialBlock where
  space : ModuleCat ℂ
  D : space →ₗ[ℂ] space
  sign : space →ₗ[ℂ] space
  square (v : space) : D (D v) = 0
  invol (v : space) : sign (sign v) = v
  anti (v : space) : sign (D v) = -D (sign v)

def DifferentialBlock.point : DifferentialBlock where
  space := ModuleCat.of ℂ ℂ
  D := 0
  sign := LinearMap.id
  square _ := rfl
  invol _ := rfl
  anti _ := by simp

def DifferentialBlock.extend (a : Axis) (C : DifferentialBlock) : DifferentialBlock where
  space := ModuleCat.of ℂ (chartBlock a C.space)
  D := blockD a C.D
  sign := blockSign a C.sign
  square x := by apply Subtype.ext; simp [blockD,C.square]
  invol x := by apply Subtype.ext; simp [blockSign,C.invol]
  anti x := by apply Subtype.ext; simp [blockD,blockSign,C.anti]

/-- Tensor cover of any list of physical spin factors at fixed Laurent exponents. -/
def monomialCube : List Axis → DifferentialBlock
  | [] => .point
  | a :: rest => (monomialCube rest).extend a

/-- The algebraic Čech trace on complementary exponents uses the finite
chart on the left and the infinity chart on the right. -/
def axisPair (a : Axis) {W : Type*} [AddCommGroup W] [Module ℂ W] (S : V →ₗ[ℂ] V)
    (P : V → W → ℂ) (v : chartBlock a V) (w : chartBlock a.dual W) : ℂ :=
  P (S v.val.1) w.val.2.2 + P v.val.2.2 w.val.2.1

private theorem zero_left_or_right (a : Axis) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (v : chartBlock a V) (w : chartBlock a.dual W) :
    (v.val.1=0 ∨ w.val.1=0) ∧ (v.val.2.1=0 ∨ w.val.2.1=0) := by
  constructor
  · by_cases h : a.exponent < 0
    · exact Or.inl (v.property.1 h)
    · exact Or.inr (w.property.1 (by change -1-a.exponent < 0; omega))
  · by_cases h : a.twist < a.exponent
    · exact Or.inl (v.property.2 h)
    · exact Or.inr (w.property.2 (by change -2-a.twist < -1-a.exponent; omega))

def residueTensor (a : Axis) (C E : DifferentialBlock)
    (P : C.space →ₗ[ℂ] E.space →ₗ[ℂ] ℂ) :
    chartBlock a C.space →ₗ[ℂ] chartBlock a.dual E.space →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (axisPair a C.sign (fun v w => P v w))
    (by intros; simp [axisPair,add_comm,add_left_comm])
    (by intros; simp [axisPair,mul_add])
    (by intros; simp [axisPair,add_comm,add_left_comm])
    (by intros; simp [axisPair,mul_add])

/-- Tensoring a trace with the projective-line residue preserves Čech
integration by parts, including the sign on inhomogeneous total cochains. -/
theorem residueTensor_stokes (a : Axis) (C E : DifferentialBlock)
    (P : C.space →ₗ[ℂ] E.space →ₗ[ℂ] ℂ)
    (h : ∀ v w, P (C.D v) w + P (C.sign v) (E.D w) = 0)
    (v : chartBlock a C.space) (w : chartBlock a.dual E.space) :
    residueTensor a C E P (blockD a C.D v) w +
      residueTensor a C E P (blockSign a C.sign v) (blockD a.dual E.D w) = 0 := by
  obtain ⟨hl,hr⟩ := zero_left_or_right a v w
  have hL : P v.val.1 w.val.1=0 := by rcases hl with hl|hl <;> simp [hl]
  have hR : P v.val.2.1 w.val.2.1=0 := by rcases hr with hr|hr <;> simp [hr]
  have he := h (C.sign v.val.1) w.val.2.2
  simp only [C.invol] at he
  have he' := h v.val.2.2 w.val.2.1
  simp [residueTensor,axisPair,blockD,blockSign,C.invol,C.anti,hL,hR]
  linear_combination -he - he'

end Baxter.XYZ.Cech
