/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechFiniteRepresentative
import Baxter.XYZKagomeRefinementCells

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y] (e : Fin n ≃ Edge x y)

private theorem finite_chart_range (a : Laurent (Fin n)) (ha : a∈Supported {m | ∀ i,0≤m i}) :
    ∃ f : ChartRing x y,(finiteLaurent e f).coeff=a := by
  classical
  let L := (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap.comp (chartLaurentMap e false).toLinearMap
  suffices inc : Supported {m : LaurentIndex n | ∀ i,0≤m i} ≤ LinearMap.range L from inc ha
  rw [Supported,Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  let a := Finsupp.equivFunOnFinite.symm (fun j : Edge x y => (m (e.symm j)).toNat)
  have he : chartExponent e false a=m := by
    funext i
    change ((m (e.symm (e i))).toNat:ℤ)=m i
    rw [e.symm_apply_apply,Int.toNat_of_nonneg (hm i)]
  refine ⟨AddMonoidAlgebra.single a 1,?_⟩
  change (chartLaurentMap e false (AddMonoidAlgebra.single a 1)).coeff=_
  rw [chartLaurent_single,he]
  rfl

theorem finiteLaurent_reads (d : LaurentIndex n) (v : (laurentColumn d).space) :
    (finiteLaurent e (finitePolynomial (nameLaurent e (zeroSample _ v)))).coeff=zeroSample d v := by
  have name := finite_named_support e d v
  have ha : zeroSample d v∈Supported {m | ∀ i,0≤m i} := by
    apply (Finsupp.mem_supported' ℂ _).mpr
    intro m hm
    have H := (Finsupp.mem_supported' ℂ _).mp name (namePower e m) (fun h => hm (fun i => by simpa [namePower] using h (e i)))
    simpa [nameLaurent_apply,namePower,Function.comp_def] using H
  obtain ⟨f,hf⟩ := finite_chart_range e _ ha
  have H := refined_endpoint e f
  simp [constantVertex] at H
  rw [←hf,H]

theorem edge_finiteLaurent (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℝ) (l : Covector x y) :
    (finiteLaurent e (chartAugmentation (fun _ => false) (spinSymbol l))).coeff =
      zeroSample _ (((edgeCoordinates e index z).symm l).val ∅) := by
  let P := physicalColumns e index (z:ℂ)
  let b := (edgeCoordinates e index z).symm l
  rw [finite_groundEdge e index z]
  change (finiteLaurent e (finitePolynomial (nameLaurent e (zeroSample _ ((P.physicalCocycle b).val 0 ∅))))).coeff=_
  rw [finiteLaurent_reads]
  change zeroSample _ ((P.physicalCocycle b).val 0 ∅)=zeroSample _ (b.val ∅)
  rw [show (P.physicalCocycle b).val 0=b.val by simp [Columns.physicalCocycle,Columns.includeColumn]]

end Baxter.XYZ.Cech
