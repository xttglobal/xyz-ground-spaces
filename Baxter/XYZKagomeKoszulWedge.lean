/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeOverlapPairing

/-! Exterior multiplication and restriction on the chart Koszul complexes.
Adjoining a generator writes a form uniquely as a pair `(a,b)` representing
`a + e ∧ b`. The two coefficients live on the same physical spin chart. -/
noncomputable section
namespace Baxter.XYZ.Cech

/-- A Koszul chart with its exterior product. -/
structure WedgeBlock where
  block : DifferentialBlock
  product : ChainProduct block block block
  parity (x y : block.space) :
    block.sign (product.mul x y) = product.mul (block.sign x) (block.sign y)

namespace WedgeBlock

private abbrev point (R : Type) [CommRing R] [Algebra ℂ R] : WedgeBlock where
  block := {
    space := ModuleCat.of ℂ R
    D := 0
    sign := LinearMap.id
    square := fun _ => rfl
    invol := fun _ => rfl
    anti := by intro _; simp }
  product := { mul := LinearMap.mul ℂ R, deriv := by intros; simp }
  parity := by intros; rfl

/-- Multiplication by a row on the coefficients of a partially formed Koszul
complex. -/
structure Coefficient (A : WedgeBlock) where
  act : A.block.space →ₗ[ℂ] A.block.space
  chain (x) : A.block.D (act x) = act (A.block.D x)
  signed (x) : A.block.sign (act x) = act (A.block.sign x)
  left (x y) : A.product.mul (act x) y = act (A.product.mul x y)
  right (x y) : A.product.mul x (act y) = act (A.product.mul x y)

private abbrev adjoinBlock (A : WedgeBlock) (f : A.Coefficient) : DifferentialBlock where
  space := ModuleCat.of ℂ (A.block.space × A.block.space)
  D := ((A.block.D.comp (LinearMap.fst ℂ _ _)) + f.act.comp (LinearMap.snd ℂ _ _)).prod
    ((-A.block.D).comp (LinearMap.snd ℂ _ _))
  sign := A.block.sign.prodMap (-A.block.sign)
  square x := by
    apply Prod.ext
    · change A.block.D (A.block.D x.1+f.act x.2)+f.act (-A.block.D x.2)=0
      simp [A.block.square,f.chain]
    · change -A.block.D (-A.block.D x.2)=0
      simp [A.block.square]
  invol x := by
    apply Prod.ext
    · exact A.block.invol _
    · change -A.block.sign (-A.block.sign x.2)=x.2
      simp [A.block.invol]
  anti x := by
    apply Prod.ext
    · change A.block.sign (A.block.D x.1+f.act x.2) =
        -(A.block.D (A.block.sign x.1)+f.act (-A.block.sign x.2))
      rw [map_add,A.block.anti,f.signed,map_neg]
      abel
    · change -A.block.sign (-A.block.D x.2) = -(-A.block.D (-A.block.sign x.2))
      simp [A.block.anti]

private def adjoinMul (A : WedgeBlock) (f : A.Coefficient) :
    (adjoinBlock A f).space →ₗ[ℂ] (adjoinBlock A f).space →ₗ[ℂ] (adjoinBlock A f).space :=
  LinearMap.mk₂ ℂ (fun (x y : A.block.space × A.block.space) =>
    (A.product.mul x.1 y.1, A.product.mul (A.block.sign x.1) y.2 + A.product.mul x.2 y.1))
    (by intros; ext <;> simp [add_add_add_comm])
    (by intros; ext <;> simp [smul_add])
    (by intros; ext <;> simp [add_add_add_comm])
    (by intros; ext <;> simp [smul_add])

def adjoin (A : WedgeBlock) (f : A.Coefficient) : WedgeBlock where
  block := adjoinBlock A f
  product := {
    mul := adjoinMul A f
    deriv := by
      intro x y
      apply Prod.ext
      · change A.block.D (A.product.mul x.1 y.1) +
          f.act (A.product.mul (A.block.sign x.1) y.2 + A.product.mul x.2 y.1) =
          A.product.mul (A.block.D x.1+f.act x.2) y.1 +
          A.product.mul (A.block.sign x.1) (A.block.D y.1+f.act y.2)
        simp only [A.product.deriv,map_add,LinearMap.add_apply,f.left,f.right]
        abel
      · change -A.block.D (A.product.mul (A.block.sign x.1) y.2+A.product.mul x.2 y.1) =
          (A.product.mul (A.block.sign (A.block.D x.1+f.act x.2)) y.2+
            A.product.mul (-A.block.D x.2) y.1) +
          (A.product.mul (A.block.sign (A.block.sign x.1)) (-A.block.D y.2)+
            A.product.mul (-A.block.sign x.2) (A.block.D y.1+f.act y.2))
        simp only [A.product.deriv,map_add,LinearMap.add_apply,map_neg,LinearMap.neg_apply,
          f.signed,f.left,f.right,A.block.invol,A.block.anti]
        abel }
  parity x y := by
    apply Prod.ext
    · exact A.parity _ _
    · change -A.block.sign (A.product.mul (A.block.sign x.1) y.2+A.product.mul x.2 y.1) =
        A.product.mul (A.block.sign (A.block.sign x.1)) (-A.block.sign y.2) +
        A.product.mul (-A.block.sign x.2) (A.block.sign y.1)
      simp only [map_add,A.parity,map_neg,LinearMap.neg_apply]
      abel

private def pointCoefficient {R : Type} [CommRing R] [Algebra ℂ R] (r : R) :
    (point R).Coefficient where
  act := LinearMap.mul ℂ R r
  chain x := by change (0:R)=r*0; rw [mul_zero]
  signed _ := rfl
  left x y := by change (r*x)*y = r*(x*y); ring
  right x y := by change x*(r*y) = r*(x*y); ring

private def adjoinCoefficient (A : WedgeBlock) (f g : A.Coefficient)
    (h : ∀ x, f.act (g.act x)=g.act (f.act x)) : (A.adjoin f).Coefficient where
  act := g.act.prodMap g.act
  chain x := by
    apply Prod.ext
    · change A.block.D (g.act x.1)+f.act (g.act x.2) = g.act (A.block.D x.1+f.act x.2)
      rw [g.chain,h,map_add]
    · change -A.block.D (g.act x.2)=g.act (-A.block.D x.2)
      rw [g.chain,map_neg]
  signed x := by
    apply Prod.ext
    · exact g.signed _
    · change -A.block.sign (g.act x.2)=g.act (-A.block.sign x.2)
      rw [g.signed,map_neg]
  left x y := by
    apply Prod.ext
    · exact g.left _ _
    · change A.product.mul (A.block.sign (g.act x.1)) y.2 + A.product.mul (g.act x.2) y.1 =
        g.act (A.product.mul (A.block.sign x.1) y.2 + A.product.mul x.2 y.1)
      rw [g.signed,g.left,g.left,map_add]
  right x y := by
    apply Prod.ext
    · exact g.right _ _
    · change A.product.mul (A.block.sign x.1) (g.act y.2) + A.product.mul x.2 (g.act y.1) =
        g.act (A.product.mul (A.block.sign x.1) y.2 + A.product.mul x.2 y.1)
      rw [g.right,g.right,map_add]

/-- Alongside the exterior factors we keep every coefficient multiplication.
On the two affine charts these are the polynomial and Laurent coefficients. -/
structure Chart (R : Type) [CommRing R] [Algebra ℂ R] where
  wedge : WedgeBlock
  scalar : R → wedge.Coefficient
  one (x) : (scalar 1).act x = x
  mul (r s : R) (x) : (scalar (r*s)).act x = (scalar r).act ((scalar s).act x)
  commute (r s : R) (x) : (scalar r).act ((scalar s).act x) =
    (scalar s).act ((scalar r).act x)

def chart {R : Type} [CommRing R] [Algebra ℂ R] : List R → Chart R
  | [] => { wedge := point R, scalar := pointCoefficient,
            one := fun x => one_mul x, mul := fun r s x => mul_assoc r s x, commute := by
              intro r s x; change r*(s*x)=s*(r*x); ring }
  | r :: rs =>
      let C := chart rs
      { wedge := C.wedge.adjoin (C.scalar r)
        scalar := fun s => adjoinCoefficient _ _ _ (C.commute r s)
        one := fun x => Prod.ext (C.one x.1) (C.one x.2)
        mul := fun a b x => Prod.ext (C.mul a b x.1) (C.mul a b x.2)
        commute := fun a b x => Prod.ext (C.commute a b x.1) (C.commute a b x.2) }

end WedgeBlock
end Baxter.XYZ.Cech
