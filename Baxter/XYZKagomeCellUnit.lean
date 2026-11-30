/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCellPhysical
import Baxter.XYZKagomeCellLocalization
import Baxter.XYZKagomePhysicalExcision

/-! On every cubical intersection the two principal characters generate
the unit ideal together with the ordered physical face rows. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y] (e : Fin n ≃ Edge x y) (c : Fin n → Option Bool)

theorem chartProduct_character (s : Bool) :
    cellCoordinates e c (chartProduct (cellChoice c ∘ e.symm) s)=AddMonoidAlgebra.single (cellDenominator s c) 1 := by
  rw [chartProduct,map_prod]
  simp only [site_polynomial,AddMonoidAlgebra.prod_single,Finset.prod_const_one]
  congr 1
  apply Subtype.ext
  funext i
  change (∑ j : Edge x y,siteExponent c (e.symm j) s : cellSemigroup c).val i=_
  have ev (S : Finset (Edge x y)) :
      (∑ j ∈ S,siteExponent c (e.symm j) s : cellSemigroup c).val i =
        ∑ j ∈ S,(siteExponent c (e.symm j) s).val i := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert j S h ih => simp only [Finset.sum_insert h]; exact congrArg (_+·) ih
  rw [ev,Finset.sum_eq_single (e i)]
  · simpa only [e.symm_apply_apply,cellDenominator,principalCharacter] using site_at c i s
  · intro j _ h
    exact site_elsewhere c (fun eq => h (by simpa using congrArg e eq.symm)) s
  · simp

def cellRows (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ) (i : Fin k) : cellRing c :=
  cellCoordinates e c (chartFaceRow z (cellChoice c ∘ e.symm) (index i).1 (index i).2)

private theorem generated_ofFn {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) :
    LocalKoszul.generated (List.ofFn f)=Ideal.span (Set.range f) := by
  induction k with
  | zero => simp [LocalKoszul.generated]
  | succ k ih =>
    rw [List.ofFn_succ,LocalKoszul.generated,ih]
    have eq : Set.range f=Set.range (fun i : Fin k => f i.succ) ∪ {f 0} := by
      ext r
      constructor
      · rintro ⟨i,rfl⟩
        induction i using Fin.cases with
        | zero => exact Or.inr rfl
        | succ i => exact Or.inl ⟨i,rfl⟩
      · rintro (⟨i,rfl⟩|hr)
        · exact ⟨i.succ,rfl⟩
        · exact ⟨0,hr.symm⟩
    rw [eq,Ideal.span_union]

theorem cell_rows_denominators_unit (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ) (hz : z^2≠1)
    (powers : Bool → ℕ) :
    LocalKoszul.generated (List.ofFn (cellRows e c index z)) ⊔
      Ideal.span (Set.range (fun b => (AddMonoidAlgebra.single (cellDenominator b c) (1:ℂ))^(powers b)))=⊤ := by
  let F := (cellCoordinates e c).toRingHom
  have hu := congrArg (Ideal.map F) (physical_chart_unit z hz (cellChoice c ∘ e.symm) powers)
  rw [Ideal.map_sup,Ideal.map_top,chartFaceIdeal,Ideal.map_span,Ideal.map_span,←Set.range_comp,←Set.range_comp] at hu
  rw [generated_ofFn]
  convert hu using 2
  · congr 1
    ext r
    exact ⟨fun ⟨i,h⟩ => ⟨index i,h⟩,fun ⟨j,h⟩ => ⟨index.symm j,by simpa [cellRows,F] using h⟩⟩
  · congr 1
    ext r
    simp [F,Function.comp_apply,map_pow,chartProduct_character]

end Baxter.XYZ.Cech
