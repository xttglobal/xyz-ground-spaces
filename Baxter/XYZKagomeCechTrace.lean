/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechAxis

/-! Complementary-exponent residue pairing and its multiplication adjoints
on the whole cubical Čech representative, in every cochain degree. -/
noncomputable section
namespace Baxter.XYZ.Cech

def cubeTrace : (as : List Axis) → (monomialCube as).space →ₗ[ℂ]
    (monomialCube (as.map Axis.dual)).space →ₗ[ℂ] ℂ
  | [] => LinearMap.mul ℂ ℂ
  | a :: as => residueTensor a _ _ (cubeTrace as)

theorem cubeTrace_stokes (as : List Axis) (v : (monomialCube as).space)
    (w : (monomialCube (as.map Axis.dual)).space) :
    cubeTrace as ((monomialCube as).D v) w + cubeTrace as ((monomialCube as).sign v)
      ((monomialCube (as.map Axis.dual)).D w) = 0 := by
  induction as with
  | nil => change (0:ℂ)*(show ℂ from w)+(show ℂ from v)*0=0; simp
  | cons a as ih => exact residueTensor_stokes a _ _ _ ih v w

/-- A monomial of section degree 'width' has exponent between zero and
that degree; it embeds the source chart support into the target support. -/
structure AxisShift where
  source : Axis
  width : ℕ
  power : ℕ
  bound : power ≤ width

def AxisShift.dest (s : AxisShift) : Axis := ⟨s.source.twist+s.width,s.source.exponent+s.power⟩

def AxisShift.dual (s : AxisShift) : AxisShift := ⟨s.dest.dual,s.width,s.power,s.bound⟩

theorem AxisShift.dual_dest (s : AxisShift) : s.dual.dest = s.source.dual := by
  cases s
  simp [AxisShift.dual,AxisShift.dest,Axis.dual]; omega

private def transport {a b : Axis} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (lo : b.exponent<0 → a.exponent<0)
    (hi : b.twist<b.exponent → a.twist<a.exponent) (f : V →ₗ[ℂ] W) :
    chartBlock a V →ₗ[ℂ] chartBlock b W where
  toFun x := ⟨(f x.val.1,f x.val.2.1,f x.val.2.2),
    fun h => by simp [x.property.1 (lo h)],fun h => by simp [x.property.2 (hi h)]⟩
  map_add' x y := by apply Subtype.ext; simp
  map_smul' r x := by apply Subtype.ext; simp

private theorem source_support (s : AxisShift) :
    (s.dest.exponent<0 → s.source.exponent<0) ∧
    (s.dest.twist<s.dest.exponent → s.source.twist<s.source.exponent) := by
  have h := s.bound
  simp only [AxisShift.dest]
  omega

def translateCube : (s : List AxisShift) →
    (monomialCube (s.map AxisShift.source)).space →ₗ[ℂ] (monomialCube (s.map AxisShift.dest)).space
  | [] => LinearMap.id
  | s :: ss => transport (source_support s).1 (source_support s).2 (translateCube ss)

def translateDual : (s : List AxisShift) →
    (monomialCube ((s.map AxisShift.dest).map Axis.dual)).space →ₗ[ℂ]
      (monomialCube ((s.map AxisShift.source).map Axis.dual)).space
  | [] => LinearMap.id
  | s :: ss => transport
      (by have h := (source_support s.dual).1; rw [AxisShift.dual_dest] at h; exact h)
      (by have h := (source_support s.dual).2; rw [AxisShift.dual_dest] at h; exact h)
      (translateDual ss)

theorem translateCube_chain (ss : List AxisShift) (v) :
    (monomialCube (ss.map AxisShift.dest)).D (translateCube ss v) =
      translateCube ss ((monomialCube (ss.map AxisShift.source)).D v) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    apply Subtype.ext
    apply Prod.ext (ih v.val.1)
    apply Prod.ext (ih v.val.2.1)
    change translateCube ss v.val.2.1-translateCube ss v.val.1 -
      (monomialCube (ss.map AxisShift.dest)).D (translateCube ss v.val.2.2) = translateCube ss (_-_-_)
    rw [map_sub,map_sub,ih]

theorem translateCube_sign (ss : List AxisShift) (v) :
    (monomialCube (ss.map AxisShift.dest)).sign (translateCube ss v) =
      translateCube ss ((monomialCube (ss.map AxisShift.source)).sign v) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    apply Subtype.ext
    apply Prod.ext (ih v.val.1)
    apply Prod.ext (ih v.val.2.1)
    change -(monomialCube (ss.map AxisShift.dest)).sign (translateCube ss v.val.2.2) = translateCube ss (-_)
    rw [map_neg,ih]

/-- At chain level, shifting by any monomial on the left is adjoint to its
homogeneous multiplication on the right in the complementary twist. -/
theorem cubeTrace_monomial_adjoint (ss : List AxisShift) (v w) :
    cubeTrace (ss.map AxisShift.dest) (translateCube ss v) w =
      cubeTrace (ss.map AxisShift.source) v (translateDual ss w) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change cubeTrace (ss.map AxisShift.dest)
        ((monomialCube (ss.map AxisShift.dest)).sign (translateCube ss v.val.1)) w.val.2.2 +
        cubeTrace (ss.map AxisShift.dest) (translateCube ss v.val.2.2) w.val.2.1 =
      cubeTrace (ss.map AxisShift.source) ((monomialCube (ss.map AxisShift.source)).sign v.val.1)
        (translateDual ss w.val.2.2) + cubeTrace (ss.map AxisShift.source) v.val.2.2 (translateDual ss w.val.2.1)
    rw [translateCube_sign,ih,ih]

/-- One coefficient of a cubical cochain on a given chart intersection. -/
def chartCoefficient : (as : List Axis) → List (Option Bool) → (monomialCube as).space →ₗ[ℂ] ℂ
  | [],_ => LinearMap.id
  | _ :: _,[] => 0
  | a :: as,i :: cell =>
      let U := (monomialCube as).space
      let pr : U × U × U →ₗ[ℂ] U := match i with
        | some false => LinearMap.fst ℂ U _
        | some true => (LinearMap.fst ℂ U U).comp (LinearMap.snd ℂ U _)
        | none => (LinearMap.snd ℂ U U).comp (LinearMap.snd ℂ U _)
      (chartCoefficient as cell).comp (pr.comp (chartBlock a U).subtype)

theorem chartCoefficient_ext (as : List Axis) (v w : (monomialCube as).space)
    (h : ∀ cell, chartCoefficient as cell v = chartCoefficient as cell w) : v=w := by
  induction as with
  | nil => exact h []
  | cons a as ih =>
    apply Subtype.ext
    exact Prod.ext (ih _ _ (fun cell => h (some false :: cell)))
      (Prod.ext (ih _ _ (fun cell => h (some true :: cell))) (ih _ _ (fun cell => h (none :: cell))))

theorem chartCoefficient_translate (ss : List AxisShift) (cell : List (Option Bool)) (v) :
    chartCoefficient (ss.map AxisShift.dest) cell (translateCube ss v) =
      chartCoefficient (ss.map AxisShift.source) cell v := by
  induction ss generalizing cell with
  | nil => rfl
  | cons s ss ih =>
    cases cell with
    | nil => rfl
    | cons i cell =>
      cases i with
      | none => exact ih cell _
      | some b => cases b <;> exact ih cell _

end Baxter.XYZ.Cech
