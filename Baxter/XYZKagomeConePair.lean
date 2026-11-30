/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeConeDual

/-! The dual of an exterior-generator cone identifies with the cone on the
transposed row in the complementary exterior order. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LinearMap

abbrev SquareZero.negative (C : SquareZero) : SquareZero where
  V := C.V
  d := -C.d
  square x := by change -C.d (-C.d x)=0; simp [C.square]

def Chain.transposeNegative {C D : SquareZero} (f : Chain C D) :
    Chain D.dual.negative C.dual.negative where
  linear := f.linear.dualMap
  commutes l := by
    apply LinearMap.ext
    intro x
    change -l (f.linear (C.d x)) = -l (D.d (f.linear x))
    rw [f.commutes]

def Chain.thenMap {A B C : SquareZero} (f : Chain A B) (g : Chain B C) : Chain A C where
  linear := g.linear.comp f.linear
  commutes x := by change C.d (g.linear (f.linear x)) = g.linear (f.linear (A.d x)); rw [g.commutes,f.commutes]

theorem Chain.complete_comp {A B C : SquareZero} (f : Chain A B) (g : Chain B C)
    (hf : f.complete) (hg : g.complete) : (f.thenMap g).complete := by
  intro x z hx he
  have hfx : B.d (f.linear x)=0 := by rw [f.commutes,hx,map_zero]
  obtain ⟨b,c,hb,hc⟩ := hg (f.linear x) z hfx he
  obtain ⟨a,y,ha,hy⟩ := hf x b hx hb.symm
  refine ⟨a,g.linear y+c,ha,?_⟩
  change g.linear (f.linear a)+C.d (g.linear y+c)=z
  rw [map_add,g.commutes,←add_assoc,← map_add,hy,hc]

theorem Chain.complete_of_bijective {A B : SquareZero} (f : Chain A B)
    (h : Function.Bijective f.linear) : f.complete := by
  intro x y _ he
  obtain ⟨a,ha⟩ := h.surjective y
  refine ⟨a,0,h.injective ?_,?_⟩
  · rw [← f.commutes,ha,← he]
  · rw [ha,map_zero,add_zero]

private def exchangeDual {C D : SquareZero} :
    (Module.Dual ℂ C.V × Module.Dual ℂ D.V) →ₗ[ℂ] Module.Dual ℂ (D.V × C.V) where
  toFun z := z.2.comp (fst ℂ D.V C.V) + z.1.comp (snd ℂ D.V C.V)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change (a.2 x.1+b.2 x.1)+(a.1 x.2+b.1 x.2)=(a.2 x.1+a.1 x.2)+(b.2 x.1+b.1 x.2)
    abel
  map_smul' r a := by
    apply LinearMap.ext
    intro x
    change r • (a.2 x.1) + r • (a.1 x.2) = r • (a.2 x.1+a.1 x.2)
    rw [smul_add]

private theorem exchangeDual_bijective (C D : SquareZero) :
    Function.Bijective (exchangeDual (C:=C) (D:=D)) := by
  constructor
  · intro u v h
    apply Prod.ext
    · ext x
      have H := DFunLike.congr_fun h (0,x)
      simpa [exchangeDual] using H
    · ext y
      have H := DFunLike.congr_fun h (y,0)
      simpa [exchangeDual] using H
  · intro l
    refine ⟨(l.comp (inr ℂ D.V C.V),l.comp (inl ℂ D.V C.V)),?_⟩
    apply LinearMap.ext
    intro v
    change l (v.1,0)+l (0,v.2)=l v
    rw [←map_add]
    congr 1
    simp

def transposeCone (C D : SquareZero) (g : Chain C D) :
    Chain (SquareZero.cone g.transposeNegative) (SquareZero.cone g).dual where
  linear := exchangeDual
  commutes l := by
    apply LinearMap.ext
    intro z
    change l.2 (D.d z.1+g.linear z.2) + l.1 (-C.d z.2) =
      -(-l.2 (D.d z.1)) + ( -l.1 (C.d z.2) + l.2 (g.linear z.2))
    rw [map_add,map_neg,neg_neg]
    abel

/-- Adjoining a row and its complementary transposed row preserves
perfectness of the coefficient trace. -/
theorem cone_pair_complete {A B C D : SquareZero} (f : Chain A B) (g : Chain C D)
    (a : Chain A D.dual.negative) (b : Chain B C.dual.negative)
    (adjoint : ∀ x,b.linear (f.linear x)=g.linear.dualMap (a.linear x))
    (ha : a.complete) (hb : b.complete) :
    ((coneChain f g.transposeNegative a b adjoint).thenMap (transposeCone C D g)).complete :=
  Chain.complete_comp _ _ (coneChain_complete _ _ _ _ adjoint ha hb)
    (Chain.complete_of_bijective _ (exchangeDual_bijective _ _))

end Baxter.XYZ.Cech
