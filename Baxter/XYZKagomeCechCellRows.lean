/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechCellRings
import Baxter.XYZKagomeCechRows
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Physical homogeneous multiplication in the localized coefficient
rings of all spin-product cells. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

def cellEmbedding (c : Fin n → Option Bool) : cellRing c →+* AddMonoidAlgebra ℂ (LaurentIndex n) :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (cellSemigroup c).subtype

theorem cellEmbedding_injective (c : Fin n → Option Bool) : Function.Injective (cellEmbedding c) :=
  AddMonoidAlgebra.mapDomain_injective (f:=(cellSemigroup c).subtype) Subtype.val_injective

theorem cellEmbedding_trivialize (d : LaurentIndex n) (c : Fin n → Option Bool)
    (v : cellLaurent d (List.ofFn c)) (k : LaurentIndex n) :
    (cellEmbedding c (trivializeCell d c v)).coeff k = v.val (k+cellWeight d c) := by
  change Finsupp.mapDomain (fun t : cellSemigroup c => t.val) _ k=_
  by_cases h : k∈cellSemigroup c
  · exact (Finsupp.mapDomain_apply Subtype.val_injective _ (⟨k,h⟩ : cellSemigroup c)).trans
      (trivializeCell_coeff d c v _)
  · rw [Finsupp.mapDomain_of_not_mem_image_support (fun ⟨t,_,ht⟩ => h (ht ▸ t.property))]
    exact (v.property _ (fun h' => h (by simpa using (cellWeight_support d _ c).mp h'))).symm

def regularMonomial (c : Fin n → Option Bool) (w p : Fin n → ℕ) (hp : ∀ i,p i≤w i) : cellSemigroup c :=
  ⟨fun i => (p i : ℤ) - if c i=some true then (w i : ℤ) else 0,fun i => by
    constructor
    · intro h
      simp [h]
    · intro h
      simpa [h] using (show (p i : ℤ)≤(w i : ℤ) by exact_mod_cast hp i)⟩

private theorem spinWeights (d k : LaurentIndex n) (c : Fin n → Option Bool) (w p : Fin n → ℕ)
    (hp : ∀ i,p i≤w i) :
    k+cellWeight (addPowers d w) c-(fun i => (p i : ℤ)) =
      -(regularMonomial c w p hp).val+k+cellWeight d c := by
  funext i
  change k i + (if c i=some true then d i+w i else 0) - p i =
    -(p i - (if c i=some true then (w i : ℤ) else 0))+k i+(if c i=some true then d i else 0)
  split_ifs <;> ring

/-- A monomial of a physical face row acts on each cell by multiplying
the associated ordinary coordinate-ring character. -/
theorem cell_monomial (d : LaurentIndex n) (c : Fin n → Option Bool)
    (w p : Fin n → ℕ) (hp : ∀ i,p i≤w i) (v : (laurentColumn d).space) :
    let t := addPowers d w
    let y := multiplyMonomial d w p hp v
    trivializeCell t c ⟨sample t (List.ofFn c) y,sample_cellLaurent t y _ (List.length_ofFn)⟩ =
      AddMonoidAlgebra.single (regularMonomial c w p hp) 1 *
        trivializeCell d c ⟨sample d (List.ofFn c) v,sample_cellLaurent d v _ List.length_ofFn⟩ := by
  dsimp only
  apply cellEmbedding_injective c
  apply AddMonoidAlgebra.coeff_injective
  ext k
  rw [map_mul,cellEmbedding_trivialize]
  change (sample _ (List.ofFn c) (multiplyMonomial d w p hp v)) _=_
  rw [sample_monomial,translate_coeff,spinWeights d k c w p hp]
  have single : cellEmbedding c (AddMonoidAlgebra.single (regularMonomial c w p hp) 1) =
      AddMonoidAlgebra.single (regularMonomial c w p hp).val 1 := by simp [cellEmbedding]
  rw [single,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,cellEmbedding_trivialize]

end Baxter.XYZ.Cech
