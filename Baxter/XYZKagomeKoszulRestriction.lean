/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeKoszulWedge

/-! Restriction of exterior Koszul forms across a spin coordinate change. -/
noncomputable section
namespace Baxter.XYZ.Cech.WedgeBlock

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

structure Restriction (φ : R →ₐ[ℂ] S) (A : Chart R) (B : Chart S) where
  base : ChartMap A.wedge.block B.wedge.block
  scalar (r : R) (x) : base.map ((A.scalar r).act x) = (B.scalar (φ r)).act (base.map x)
  wedge (x y) : base.map (A.wedge.product.mul x y) = B.wedge.product.mul (base.map x) (base.map y)

structure RowChange (φ : R →ₐ[ℂ] S) where
  source : R
  target : S
  scale : S
  row : φ source = scale*target

def restriction (φ : R →ₐ[ℂ] S) : (rows : List (RowChange φ)) →
    Restriction φ (chart (rows.map RowChange.source)) (chart (rows.map RowChange.target))
  | [] => {
    base := {
      map := φ.toLinearMap
      chain := fun _ => (map_zero φ.toLinearMap).symm
      signed := fun _ => rfl }
    scalar := fun r x => map_mul φ r x
    wedge := fun x y => map_mul φ (show R from x) (show R from y) }
  | row :: rows =>
    let A := chart (rows.map RowChange.source)
    let B := chart (rows.map RowChange.target)
    let F := restriction φ rows
    let q := B.scalar row.scale
    { base := { map := F.base.map.prodMap (q.act.comp F.base.map)
                chain := by
                  intro x
                  apply Prod.ext
                  · change B.wedge.block.D (F.base.map x.1) +
                        (B.scalar row.target).act (q.act (F.base.map x.2)) =
                      F.base.map (A.wedge.block.D x.1 + (A.scalar row.source).act x.2)
                    rw [map_add,F.base.chain,F.scalar,row.row,B.mul]
                    exact congrArg (_ + ·) (B.commute _ _ _)
                  · change -B.wedge.block.D (q.act (F.base.map x.2)) =
                      q.act (F.base.map (-A.wedge.block.D x.2))
                    rw [q.chain,F.base.chain,map_neg,map_neg]
                signed := by
                  intro x
                  apply Prod.ext
                  · exact F.base.signed _
                  · change -B.wedge.block.sign (q.act (F.base.map x.2)) =
                      q.act (F.base.map (-A.wedge.block.sign x.2))
                    rw [q.signed,F.base.signed,map_neg,map_neg] }
      scalar := by
        intro r x
        apply Prod.ext
        · exact F.scalar r _
        · change q.act (F.base.map ((A.scalar r).act x.2)) =
            (B.scalar (φ r)).act (q.act (F.base.map x.2))
          rw [F.scalar]
          exact B.commute _ _ _
      wedge := by
        intro x y
        apply Prod.ext
        · exact F.wedge _ _
        · change q.act (F.base.map (A.wedge.product.mul (A.wedge.block.sign x.1) y.2+
              A.wedge.product.mul x.2 y.1)) =
            B.wedge.product.mul (B.wedge.block.sign (F.base.map x.1)) (q.act (F.base.map y.2))+
            B.wedge.product.mul (q.act (F.base.map x.2)) (F.base.map y.1)
          rw [map_add,map_add,F.wedge,F.wedge,F.base.signed,q.right,q.left] }

def Restriction.twist {φ : R →ₐ[ℂ] S} {A : Chart R} {B : Chart S}
    (F : Restriction φ A B) (t : S) : ChartMap A.wedge.block B.wedge.block where
  map := (B.scalar t).act.comp F.base.map
  chain x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,(B.scalar t).chain,F.base.chain]
  signed x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,(B.scalar t).signed,F.base.signed]

theorem Restriction.twist_product {φ : R →ₐ[ℂ] S} {A : Chart R} {B : Chart S}
    (F : Restriction φ A B) (u v : S) (x y : A.wedge.block.space) :
    (F.twist (u*v)).map (A.wedge.product.mul x y) =
      B.wedge.product.mul ((F.twist u).map x) ((F.twist v).map y) := by
  change (B.scalar (u*v)).act (F.base.map _) = _
  rw [F.wedge,B.mul]
  exact (by rw [(B.scalar u).left,(B.scalar v).right] :
    B.wedge.product.mul ((B.scalar u).act (F.base.map x)) ((B.scalar v).act (F.base.map y)) =
    (B.scalar u).act ((B.scalar v).act (B.wedge.product.mul (F.base.map x) (F.base.map y)))).symm

def restrictionOn {ι : Type} (φ : R →ₐ[ℂ] S) (src : ι → R) (dst scale : ι → S)
    (h : ∀ i, φ (src i) = scale i * dst i) (indices : List ι) :
    Restriction φ (chart (indices.map src)) (chart (indices.map dst)) := by
  let change : ι → RowChange φ := fun i => ⟨src i,dst i,scale i,h i⟩
  simpa [change,List.map_map,Function.comp_def] using restriction φ (indices.map change)

end Baxter.XYZ.Cech.WedgeBlock
