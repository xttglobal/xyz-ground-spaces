/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAffineRows
import Baxter.XYZKagomeMultilinearIdeal
import Mathlib.Algebra.MvPolynomial.Funext

/-! The augmentation of the physical covectors on a mixed affine chart.
Dehomogenizing the homogeneous physical ideal gives exactly the two
unsliced trilinears at each black and white face. -/
noncomputable section
open Matrix MvPolynomial
namespace Baxter.XYZ

theorem faceFunctional_product {J : Type*} [Fintype J] [DecidableEq J] (z : ℂ) (f : Face J)
    (s : Word (Outside f)) (p : Bool) (a : J → Spinor) :
    faceFunctional z f s p (productVector a) =
      (∏ k : Outside f, a k.val (s k)) * (rows z *ᵥ tensor3 (a (f 0)) (a (f 1)) (a (f 2))) p := by
  let M : Matrix Triple Triple ℂ := fun _ j => rows z p j
  let w := (split f).symm ((false,false,false),s)
  have hw : split f w = ((false,false,false),s) := (split f).apply_symm_apply _
  have hs (k : Outside f) : w k.val=s k := congrFun (congrArg Prod.snd hw) k
  have he := lift_product_apply f M a w
  rw [lift_mulVec,hw] at he
  simp only [hs] at he
  exact he

variable {x y : ℕ} [NeZero x] [NeZero y]

def chartAugmentation (s : Word (Edge x y)) :
    SpinRing (Edge x y) →ₐ[ℂ] ChartRing x y :=
  aeval (fun i : Edge x y × Bool => chartSite s i.1 i.2)

theorem eval_chartAugmentation (s : Word (Edge x y)) (l : Covector x y) (t : Edge x y → ℂ) :
    aeval t (chartAugmentation s (spinSymbol l))=l (productVector (chartSpin s t)) := by
  have h := eval_spinSymbol l (fun i => chartSpin s t i.1 i.2)
  change _ = l (productVector (Function.curry fun i => chartSpin s t i.1 i.2))
  simpa [chartAugmentation,spinSymbol,chartSite,chartSpin,apply_ite] using h

theorem chartAugmentation_faceFunctional (z : ℂ) (s : Word (Edge x y)) (u : Cell x y × Bool)
    (p : Bool) (t : Word (Outside (honeycombFace u))) :
    chartAugmentation s (spinSymbol (faceFunctional z (honeycombFace u) t p)) =
      (∏ k : Outside (honeycombFace u),chartSite s k.val (t k)) * chartFaceRow z s u p := by
  apply MvPolynomial.funext
  intro v
  change aeval v _=aeval v _
  rw [eval_chartAugmentation,faceFunctional_product,map_mul,map_prod,evalChartFace]
  simp [chartSite,chartSpin,apply_ite]

/-- The chart augmentation identifies the full ideal of spectator
slices with the ideal of the trilinear XYZ generators on that chart. -/
theorem chartAugmentation_physicalRows (z : ℝ) (s : Word (Edge x y)) :
    Ideal.map (chartAugmentation s).toRingHom (multilinearRowIdeal x y z)=chartFaceIdeal z s := by
  let I := chartFaceIdeal (z:ℂ) s
  let L : Covector x y →ₗ[ℂ] ChartRing x y := (chartAugmentation s).toLinearMap.comp spinSymbolLinear
  let P := (I.restrictScalars ℂ).comap L
  have row_mem (side : Bool) : physicalRows x y z side ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,p,rfl⟩
    change chartAugmentation s (spinSymbol (faceFunctional (z:ℂ) (honeycombFace (u,side)) t p)) ∈ I
    rw [chartAugmentation_faceFunctional]
    exact I.mul_mem_left _ (Ideal.subset_span ⟨((u,side),p),rfl⟩)
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    exact (sup_le (row_mem false) (row_mem true)) hl
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨⟨u,side⟩,p⟩,rfl⟩
    let f := honeycombFace (u,side)
    let t : Word (Outside f) := fun k => s k.val
    let l := faceFunctional (z:ℂ) f t p
    have hside : l ∈ physicalRows x y z side := Submodule.subset_span ⟨u,t,p,rfl⟩
    have hl : l ∈ physicalRows x y z false ⊔ physicalRows x y z true := by
      cases side
      · exact Submodule.mem_sup_left hside
      · exact Submodule.mem_sup_right hside
    have h := Ideal.mem_map_of_mem (chartAugmentation s).toRingHom
      (Ideal.subset_span ⟨l,hl,rfl⟩ : spinSymbol l ∈ multilinearRowIdeal x y z)
    change chartAugmentation s (spinSymbol l) ∈ _ at h
    rw [show l=faceFunctional (z:ℂ) f t p from rfl,chartAugmentation_faceFunctional] at h
    have H : (∏ k : Outside f,chartSite s k.val (t k))=1 := Finset.prod_eq_one fun k _ => if_pos rfl
    rw [H,one_mul] at h
    exact h

end Baxter.XYZ
