/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechAxis

/-! Explicit chart homotopies give Čech acyclicity off the Laurent cohomology boxes. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def Axis.overlaps (a : Axis) := 0 ≤ a.exponent ∧ a.exponent ≤ a.twist
def Axis.missing (a : Axis) := a.exponent < 0 ∧ a.twist < a.exponent

instance (a : Axis) : Decidable a.overlaps := inferInstanceAs (Decidable (_ ∧ _))
instance (a : Axis) : Decidable a.missing := inferInstanceAs (Decidable (_ ∧ _))

def projectBlock (a : Axis) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    chartBlock a V →ₗ[ℂ] V where
  toFun x := if a.overlaps then x.val.1 else if a.missing then x.val.2.2 else 0
  map_add' x y := by split_ifs <;> simp
  map_smul' r x := by split_ifs <;> simp

def sectionBlock (a : Axis) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    V →ₗ[ℂ] chartBlock a V where
  toFun v := ⟨if a.overlaps then (v,v,0) else if a.missing then (0,0,v) else 0,by
    split_ifs with h h
    · exact ⟨fun hn => False.elim ((not_lt_of_ge h.1) hn),fun hn => False.elim ((not_lt_of_ge h.2) hn)⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
    · exact Submodule.zero_mem _⟩
  map_add' x y := by apply Subtype.ext; split_ifs <;> simp
  map_smul' r x := by apply Subtype.ext; split_ifs <;> simp

structure Contraction (B : DifferentialBlock) where
  extract : B.space →ₗ[ℂ] ℂ
  sectionMap : ℂ →ₗ[ℂ] B.space
  back : B.space → B.space
  decompose (x : B.space) : B.D (back x) + back (B.D x) = x-sectionMap (extract x)
  annihilate (x : B.space) : extract (B.D x) = 0
  closed (t : ℂ) : B.D (sectionMap t) = 0
  back_zero : back 0=0
  back_neg (v : B.space) : back (-v) = -back v

def Contraction.point : Contraction DifferentialBlock.point where
  extract := LinearMap.id
  sectionMap := LinearMap.id
  back _ := 0
  decompose x := by change (0:ℂ)+0=(show ℂ from x)-(show ℂ from x); rw [add_zero,sub_self]
  annihilate _ := rfl
  closed _ := rfl
  back_zero := rfl
  back_neg _ := by simp

private def newBack (a : Axis) (B : DifferentialBlock) (h : Contraction B)
    (x : chartBlock a B.space) : chartBlock a B.space :=
  ⟨if 0≤a.exponent then
      if a.exponent≤a.twist then (h.back x.val.1, h.back x.val.1+x.val.2.2,0)
      else (-x.val.2.2,0,0)
    else if a.exponent≤a.twist then (0,x.val.2.2,0)
    else (0,0,-h.back x.val.2.2),by
    split_ifs with l r r
    · exact ⟨fun hn => False.elim ((not_lt_of_ge l) hn),fun hn => False.elim ((not_lt_of_ge r) hn)⟩
    · exact ⟨fun hn => False.elim ((not_lt_of_ge l) hn),fun _ => rfl⟩
    · exact ⟨fun _ => rfl,fun hn => False.elim ((not_lt_of_ge r) hn)⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩⟩

def Contraction.extend (a : Axis) (B : DifferentialBlock) (h : Contraction B) :
    Contraction (B.extend a) where
  extract := h.extract.comp (projectBlock a B.space)
  sectionMap := (sectionBlock a B.space).comp h.sectionMap
  back := newBack a B h
  decompose x := by
    have dec (v : B.space) : B.D (h.back v) = v-h.sectionMap (h.extract v)-h.back (B.D v) :=
      eq_sub_of_add_eq (h.decompose v)
    apply Subtype.ext
    change (blockD a B.D (newBack a B h x)).val + (newBack a B h (blockD a B.D x)).val =
      x.val - (sectionBlock a B.space (h.sectionMap (h.extract (projectBlock a B.space x)))).val
    by_cases l : 0≤a.exponent <;> by_cases r : a.exponent≤a.twist
    all_goals
      first | have hl0 : x.val.1=0 := x.property.1 (by omega) | skip
      first | have hr0 : x.val.2.1=0 := x.property.2 (by omega) | skip
      simp [Axis.overlaps,Axis.missing,show (a.exponent<0 ↔ ¬0≤a.exponent) from lt_iff_not_ge,
        show (a.twist<a.exponent ↔ ¬a.exponent≤a.twist) from lt_iff_not_ge, *, newBack,blockD,projectBlock,sectionBlock,Prod.ext_iff,
        LinearMap.coe_mk,AddHom.coe_mk,h.back_neg]
    all_goals first | rfl | abel
  annihilate x := by
    change h.extract (projectBlock a B.space (blockD a B.D x))=0
    by_cases l : 0≤a.exponent <;> by_cases r : a.exponent≤a.twist
    all_goals
      first | have hl0 : x.val.1=0 := x.property.1 (by omega) | skip
      first | have hr0 : x.val.2.1=0 := x.property.2 (by omega) | skip
      simp [Axis.overlaps,Axis.missing,show (a.exponent<0 ↔ ¬0≤a.exponent) from lt_iff_not_ge,
        show (a.twist<a.exponent ↔ ¬a.exponent≤a.twist) from lt_iff_not_ge, *, projectBlock,blockD,LinearMap.coe_mk,AddHom.coe_mk,h.annihilate]
  closed t := by
    apply Subtype.ext
    change (blockD a B.D (sectionBlock a B.space (h.sectionMap t))).val=0
    by_cases l : 0≤a.exponent <;> by_cases r : a.exponent≤a.twist <;>
      simp [Axis.overlaps,Axis.missing,show (a.exponent<0 ↔ ¬0≤a.exponent) from lt_iff_not_ge,
        show (a.twist<a.exponent ↔ ¬a.exponent≤a.twist) from lt_iff_not_ge,l,r,sectionBlock,blockD,LinearMap.coe_mk,AddHom.coe_mk,h.closed]
  back_zero := by
    apply Subtype.ext
    change (newBack a B h (0 : chartBlock a B.space)).val=0
    by_cases l : 0≤a.exponent <;> by_cases r : a.exponent≤a.twist <;>
      simp [newBack,l,r,h.back_zero]

  back_neg v := by
    apply Subtype.ext
    let w : chartBlock a B.space := v
    change (newBack a B h (-w)).val= -(newBack a B h w).val
    by_cases l : 0≤a.exponent <;> by_cases r : a.exponent≤a.twist <;>
      simp [newBack,l,r,h.back_neg,add_comm]

def cubeContraction : (as : List Axis) → Contraction (monomialCube as)
  | [] => .point
  | a :: as => (cubeContraction as).extend a _

/-- A closed cubical Čech cochain is exact precisely when its one Laurent
cohomology coefficient vanishes. All square and higher cubical faces enter
the differential used here. -/
theorem cube_exact_iff (as : List Axis) (x : (monomialCube as).space)
    (hx : (monomialCube as).D x = 0) :
    (∃ y, (monomialCube as).D y=x) ↔ (cubeContraction as).extract x=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact (cubeContraction as).annihilate y
  · intro h
    refine ⟨(cubeContraction as).back x,?_⟩
    simpa [hx,h,(cubeContraction as).back_zero] using (cubeContraction as).decompose x

end Baxter.XYZ.Cech
