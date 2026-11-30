/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechCellRows
import Baxter.XYZKagomeAffineRows

/-! Chart dehomogenization of the physical face rows at arbitrary
intersections in the product cover. -/
noncomputable section
open MvPolynomial
namespace Baxter.XYZ.Cech

variable {n x y : ℕ}

def cellChoice (c : Fin n → Option Bool) (i : Fin n) : Bool := decide (c i=some true)

def cellVariableExponent (c : Fin n → Option Bool) (i : Fin n) : cellSemigroup c :=
  ⟨Pi.single i (if cellChoice c i then -1 else 1),fun k => by
    by_cases h : k=i
    · subst k
      simp only [Pi.single_eq_same]
      cases h : c i with
      | none => simp
      | some b => cases b <;> simp [cellChoice,h]
    · simp [Pi.single_eq_of_ne h]⟩

def cellCoordinates (e : Fin n ≃ Edge x y) (c : Fin n → Option Bool) : ChartRing x y →ₐ[ℂ] cellRing c :=
  aeval (fun j => AddMonoidAlgebra.single (cellVariableExponent c (e.symm j)) 1)

def siteExponent (c : Fin n → Option Bool) (i : Fin n) (b : Bool) : cellSemigroup c :=
  if cellChoice c i=b then 0 else cellVariableExponent c i

theorem site_polynomial (e : Fin n ≃ Edge x y) (c : Fin n → Option Bool) (j : Edge x y) (b : Bool) :
    cellCoordinates e c (chartSite (cellChoice c ∘ e.symm) j b) =
      AddMonoidAlgebra.single (siteExponent c (e.symm j) b) 1 := by
  by_cases h : cellChoice c (e.symm j)=b
  · simp [chartSite,siteExponent,Function.comp_apply,h]; rfl
  · simp [chartSite,siteExponent,cellCoordinates,Function.comp_apply,h]

private theorem local_bit (P : Prop) [Decidable P] (b : Bool) :
    (b.toNat:ℤ)-(if P then 1 else 0) =
      if decide P=b then 0 else if decide P then -1 else 1 := by
  by_cases h : P <;> cases b <;> simp [h]

theorem site_at (c : Fin n → Option Bool) (i : Fin n) (b : Bool) :
    (siteExponent c i b).val i = (b.toNat : ℤ)-(if c i=some true then 1 else 0) := by
  rw [local_bit]
  change (siteExponent c i b).val i=if cellChoice c i=b then 0 else if cellChoice c i then -1 else 1
  by_cases h : cellChoice c i=b <;> simp [siteExponent,h,cellVariableExponent]

theorem site_elsewhere (c : Fin n → Option Bool) {i k : Fin n} (hk : k≠i) (b : Bool) :
    (siteExponent c i b).val k=0 := by
  unfold siteExponent
  split_ifs
  · rfl
  · exact Pi.single_eq_of_ne hk _

private theorem row_local_power (e : Fin n ≃ Edge x y) (c : Fin n → Option Bool)
    (v : Cell x y × Bool) (j : Triple) :
    siteExponent c (numberedFace e v 0) j.1+siteExponent c (numberedFace e v 1) j.2.1+
      siteExponent c (numberedFace e v 2) j.2.2=regularMonomial c _ _ (rowPower_le e v j) := by
  apply Subtype.ext
  funext k
  let f := numberedFace e v
  have h (a : Fin 3) : k=f a ↔ e k=honeycombFace v a := e.eq_symm_apply
  have expand : (regularMonomial c _ _ (rowPower_le e v j)).val k =
      (rowPower e v j k : ℤ) - if c k=some true then (rowWidth e v k:ℤ) else 0 := rfl
  change (siteExponent c (f 0) j.1).val k + (siteExponent c (f 1) j.2.1).val k +
    (siteExponent c (f 2) j.2.2).val k=_
  rw [expand]
  by_cases a : k=f 0
  · have b : k≠f 1 := a ▸ f.injective.ne (by decide)
    have d : k≠f 2 := a ▸ f.injective.ne (by decide)
    rw [site_elsewhere c b,site_elsewhere c d,add_zero,add_zero,←a,site_at]
    simp [rowPower,rowWidth,(h 0).mp a]
  by_cases b : k=f 1
  · have d : k≠f 2 := b ▸ f.injective.ne (by decide)
    rw [site_elsewhere c a,site_elsewhere c d,zero_add,add_zero,←b,site_at]
    simp [rowPower,rowWidth,(h 1).mp b]
  by_cases d : k=f 2
  · rw [site_elsewhere c a,site_elsewhere c b,zero_add,zero_add,←d,site_at]
    simp [rowPower,rowWidth,(h 2).mp d]
  · rw [site_elsewhere c a,site_elsewhere c b,site_elsewhere c d,zero_add,zero_add]
    simp [rowPower,rowWidth,mt (h 0).mpr a,mt (h 1).mpr b,mt (h 2).mpr d]

/-- All eight multilinear coordinate characters assemble with the
physical row coefficients on the affine coordinate ring. -/
theorem physical_row_cell_polynomial (e : Fin n ≃ Edge x y) (c : Fin n → Option Bool)
    (z : ℂ) (v : Cell x y × Bool) (p : Bool) :
    cellCoordinates e c (chartFaceRow z (cellChoice c ∘ e.symm) v p) =
      ∑ j : Triple, AddMonoidAlgebra.single (regularMonomial c _ _ (rowPower_le e v j)) (rows z p j) := by
  rw [chartFaceRow,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul,site_polynomial,AddMonoidAlgebra.single_mul_single,one_mul]
  rw [show cellCoordinates e c (C (rows z p j))=algebraMap ℂ (cellRing c) (rows z p j) from
    (cellCoordinates e c).commutes (rows z p j)]
  rw [show algebraMap ℂ (cellRing c) (rows z p j) = AddMonoidAlgebra.single 0 (rows z p j) from rfl,
    AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
  congr 1
  exact row_local_power e c v j

end Baxter.XYZ.Cech
