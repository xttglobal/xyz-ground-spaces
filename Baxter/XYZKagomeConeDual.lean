/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic

/-! Cone induction for duality of a bounded sequence of Čech--Koszul columns.
The dual differential is the transpose, so the two physical Koszul boundary
maps enter in opposite order in the cone and its dual. -/
noncomputable section
open LinearMap
namespace Baxter.XYZ.Cech

structure SquareZero where
  V : ModuleCat.{0} ℂ
  d : V →ₗ[ℂ] V
  square (v : V) : d (d v)=0

structure Chain (C D : SquareZero) where
  linear : C.V →ₗ[ℂ] D.V
  commutes (x : C.V) : D.d (linear x)=linear (C.d x)

def Chain.complete {C D : SquareZero} (f : Chain C D) :=
  ∀ (x : C.V) (y : D.V), C.d x=0 → f.linear x=D.d y →
    ∃ (a : C.V) (b : D.V), C.d a=x ∧ f.linear a+D.d b=y

theorem complete_of_injective_surjective {C D : SquareZero} (f : Chain C D)
    (injective : ∀ x, C.d x=0 → (∃ y, f.linear x=D.d y) → ∃ a,C.d a=x)
    (surjective : ∀ y, D.d y=0 → ∃ (x : C.V) (b : D.V),
      C.d x=0 ∧ f.linear x+D.d b=y) : f.complete := by
  intro x y hx hy
  obtain ⟨a,ha⟩ := injective x hx ⟨y,hy⟩
  have hz : D.d (y-f.linear a)=0 := by rw [map_sub,f.commutes,ha,hy,sub_self]
  obtain ⟨w,b,hw,hb⟩ := surjective _ hz
  refine ⟨a+w,b,by rw [map_add,ha,hw,add_zero],?_⟩
  rw [map_add,add_assoc,hb]
  abel

def SquareZero.cone {C D : SquareZero} (f : Chain C D) : SquareZero where
  V := ModuleCat.of ℂ (D.V × C.V)
  d := ((D.d.comp (fst ℂ D.V C.V)) + f.linear.comp (snd ℂ D.V C.V)).prod
    ((-C.d).comp (snd ℂ D.V C.V))
  square x := by
    apply Prod.ext
    · change D.d (D.d x.1 + f.linear x.2)+ f.linear (-(C.d x.2))=0
      simp [D.square,f.commutes]
    · change -C.d (-C.d x.2)=0
      simp [C.square]

/-- A commuting square of coefficient maps induces the corresponding map of cones. -/
def coneChain {A B C D : SquareZero} (f : Chain A B) (g : Chain C D) (a : Chain A C)
    (b : Chain B D) (h : ∀ x, b.linear (f.linear x)=g.linear (a.linear x)) :
    Chain (SquareZero.cone f) (SquareZero.cone g) where
  linear := b.linear.prodMap a.linear
  commutes x := by
    apply Prod.ext
    · change D.d (b.linear x.1) + g.linear (a.linear x.2)=b.linear (B.d x.1 + f.linear x.2)
      rw [map_add,b.commutes,h]
    · change -C.d (a.linear x.2)=a.linear (-A.d x.2)
      rw [map_neg,a.commutes]

/-- Quasi-isomorphisms persist through the two-column total differential.
The induction constructs primitives on the two cone summands. -/
theorem coneChain_complete {A B C D : SquareZero} (f : Chain A B) (g : Chain C D)
    (a : Chain A C) (b : Chain B D) (h : ∀ x, b.linear (f.linear x)=g.linear (a.linear x))
    (ha : a.complete) (hb : b.complete) : (coneChain f g a b h).complete := by
  rintro ⟨x,y⟩ ⟨s,t⟩ hz hp
  have hxy : B.d x+f.linear y=0 := congrArg Prod.fst hz
  have hy : A.d y=0 := by
    have h' : -(A.d y)=0 := congrArg Prod.snd hz
    simpa using h'
  have hxs : b.linear x=D.d s+g.linear t := congrArg Prod.fst hp
  have hyt : a.linear y=-(C.d t) := congrArg Prod.snd hp
  obtain ⟨u,v,hu,hv⟩ := ha y (-t) hy (by simpa using hyt)
  have hcycle : B.d (x+f.linear u)=0 := by rw [map_add,f.commutes,hu,hxy]
  have hprim : b.linear (x+f.linear u)=D.d (s-g.linear v) := by
    rw [map_add,hxs,h,map_sub,g.commutes]
    rw [show a.linear u = -t - C.d v from eq_sub_of_add_eq hv, map_sub, map_neg]
    abel
  obtain ⟨U,V,hU,hV⟩ := hb _ _ hcycle hprim
  refine ⟨(U,-u),(V,v),?_,?_⟩
  · apply Prod.ext
    · change B.d U+f.linear (-u)=x
      rw [hU,map_neg]; abel
    · change -A.d (-u)=y
      simp [hu]
  · apply Prod.ext
    · change b.linear U+(D.d V+g.linear v)=s
      rw [← add_assoc,hV]
      abel
    · change a.linear (-u) + -(C.d v)=t
      rw [map_neg]
      rw [show a.linear u= -t-C.d v from eq_sub_of_add_eq hv]
      abel

abbrev SquareZero.dual (C : SquareZero) : SquareZero where
  V := ModuleCat.of ℂ (Module.Dual ℂ C.V)
  d := C.d.dualMap
  square l := by ext x; change l (C.d (C.d x))=0; rw [C.square,map_zero]

/-- A complete comparison into the algebraic dual gives the full left radical
statement on closed vectors, even for infinite-dimensional cochain spaces. -/
theorem dual_radical {C E : SquareZero} (p : Chain C E.dual) (complete : p.complete)
    (x : C.V) (hx : C.d x=0) :
    (∀ y, E.d y=0 → (show Module.Dual ℂ E.V from p.linear x) y=0) ↔ ∃ u,C.d u=x := by
  constructor
  · intro h
    have hz : p.linear x ∈ (LinearMap.ker E.d).dualAnnihilator :=
      ((LinearMap.ker E.d).mem_dualAnnihilator _).mpr h
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hz
    obtain ⟨l,hl⟩ := hz
    obtain ⟨a,b,ha,_⟩ := complete x l hx hl.symm
    exact ⟨a,ha⟩
  · rintro ⟨u,rfl⟩ y hy
    have H := congrArg (fun l : Module.Dual ℂ E.V => l y) (p.commutes u)
    change (show Module.Dual ℂ E.V from p.linear u) (E.d y) = (show Module.Dual ℂ E.V from p.linear (C.d u)) y at H
    rw [← H,hy,map_zero]

end Baxter.XYZ.Cech
