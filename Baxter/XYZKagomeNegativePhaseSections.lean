/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeUniformVertex
import Baxter.XYZKagomeColourTwist
import Baxter.XYZKagomeNegativeTraceRestriction
import Baxter.XYZKagomePhaseConstancy

/-! Constancy of the physical complementary exterior coefficients,
starting with a cocycle on the multigraded product cover. -/
noncomputable section
namespace Baxter.XYZ.Cech
open MvPolynomial Collision LocalKoszul

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y)

theorem spinEvaluation_chart (t : Fin n → ℂˣ) (s : Bool) (p : ChartRing x y) :
    spinEvaluation t (chartLaurentMap e s p)=aeval (fun j => if s then ((t (e.symm j) : ℂ)⁻¹) else ↑(t (e.symm j))) p := by
  have eq : (spinEvaluation t).comp (chartLaurentMap e s)=aeval (fun j => if s then ((t (e.symm j) : ℂ)⁻¹) else ↑(t (e.symm j))) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,chartLaurent_X,spinEvaluation_single,one_mul,aeval_X]
    have H : (∏ i,t i^(chartExponent e s (Finsupp.single j 1) i))=
        (t (e.symm j))^(if s then (-1:ℤ) else 1) := by
      rw [Finset.prod_eq_single (e.symm j)]
      · cases s <;> simp [chartExponent]
      · intro i _ hi
        have ne : e i≠j := fun h => hi (e.eq_symm_apply.mpr h)
        cases s <;> simp [chartExponent,Finsupp.single_eq_of_ne ne]
      · simp
    rw [H]
    cases s <;> simp
  exact DFunLike.congr_fun eq p

theorem uniform_vertex_read (b : Bool) (d : LaurentIndex n) (v : (laurentColumn d).space) :
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm (sample d (vertexCell (List.replicate n b)) v)=
      AddMonoidAlgebra.single (cellWeight d (uniformCell b)) 1 *
        chartLaurentMap e b (vertexPolynomial e b (affineSample (uniformCell b) d v)) := by
  rw [vertexPolynomial_embedding,←uniformCell_list]
  apply AddMonoidAlgebra.coeff_injective
  ext j
  rw [AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  change _=(cellEmbedding _ (trivializeCell d _ _)).coeff _
  rw [cellEmbedding_trivialize]
  have eq : -cellWeight d (uniformCell b)+j+cellWeight d (uniformCell b)=j := by abel
  rw [eq]; rfl

variable (index : Fin k ≃ (Cell x y × Bool) × Bool)
variable [NeZero x] [NeZero y]

omit [NeZero x] [NeZero y] in
private theorem physical_torus_point (col : Colouring x y) (tw : Fin 3 → ℂˣ) (z : ℂ)
    (row : firstRow z (fun j => (tw j : ℂ))=0 ∧ secondRow z (fun j => (tw j : ℂ))=0)
    (i : PhysicalRowIndex x y) :
    spinEvaluation (fun j => tw (col.val (e j))) (chartLaurentMap e false (rowAt x y z false i))=0 := by
  rw [spinEvaluation_chart]
  let C := Equiv.ofBijective (col.val ∘ honeycombFace i.1) (Finite.injective_iff_bijective.mp (col.property i.1))
  let u := fun j => (tw j : ℂ)
  simp only [Bool.false_eq_true,if_false,e.apply_symm_apply,rowAt,uniform_chart_row]
  change (if i.2=false then firstRow z (u ∘ C) else secondRow z (u ∘ C))=0
  rw [(ordered_row_eq z u C).1,(ordered_row_eq z u C).2]
  split_ifs <;> tauto

/-- Finite and reciprocal polynomial values of each exterior summand of
size exactly the number of cells agree on the ordered torus phase. -/
theorem negative_vertex_transition (z : ℂ) {q : ℤ} (v : (physicalColumns e index z).totalCycles q) (p : ℕ)
    (S : Finset (Fin k)) (hs : S.card=x*y) (col : Colouring x y) (tw : Fin 3 → ℂˣ)
    (row : firstRow z (fun j => (tw j : ℂ))=0 ∧ secondRow z (fun j => (tw j : ℂ))=0) :
    aeval (fun j => (tw (col.val j) : ℂ)) (vertexExterior e index false z (v.val p) S)=
      aeval (fun j => (tw (col.val j) : ℂ)⁻¹) (vertexExterior e index true z (v.val p) S) := by
  let F := spinEvaluation (fun i => tw (col.val (e i)))
  let d := spinTwist e index S
  have h := negative_cycle_transition e index z F (physical_torus_point e col tw z row) v p S
  change F ((AddMonoidAlgebra.coeffLinearEquiv ℂ).symm (sample d _ (v.val p S)))=
    F ((AddMonoidAlgebra.coeffLinearEquiv ℂ).symm (sample d _ (v.val p S))) at h
  rw [uniform_vertex_read e true,uniform_vertex_read e false,map_mul,map_mul] at h
  have hf : cellWeight d (uniformCell false)=0 := by funext i; simp [cellWeight,uniformCell]
  have ht : cellWeight d (uniformCell true)=d := by funext i; simp [cellWeight,uniformCell]
  rw [hf,ht,show F (AddMonoidAlgebra.single 0 1)=1 from map_one F,
    show F (AddMonoidAlgebra.single d 1)=1 from component_transition_one e index col tw S hs,one_mul,one_mul] at h
  simpa only [F,spinEvaluation_chart,Bool.false_eq_true,if_false,ite_true,e.apply_symm_apply,vertexExterior,affineExterior] using h.symm

/-- Every component carries constant physical exterior coefficients in
degree x*y, for each homogeneous total cycle of any degree. -/
theorem negative_component_constant (z : ℝ) (hz : 0<z) (h1 : z<1) {q : ℤ}
    (v : (physicalColumns e index (z:ℂ)).totalCycles q) (p : ℕ) (S : Finset (Fin k)) (hs : S.card=x*y)
    (col : Colouring x y) : ∃ a : ℂ,∀ u v' w : ℂ,OrderedRoots z u v' w →
      aeval (fun j => ![u,v',w] (col.val j)) (vertexExterior e index false z (v.val p) S)=a := by
  let P (b : Bool) := rename col.val (vertexExterior e index b z (v.val p) S)
  have eval (b : Bool) (t : Fin 3 → ℂ) :
      aeval t (P b)=aeval (fun j => t (col.val j)) (vertexExterior e index b z (v.val p) S) :=
    aeval_rename _ _ _
  obtain ⟨a,ha⟩ := physical_ordered_constant z hz h1 (P false) (P true) (by
    intro u v' w h hu hv hw
    let t : Fin 3 → ℂˣ := ![Units.mk0 u hu,Units.mk0 v' hv,Units.mk0 w hw]
    have H : (fun i => (t i : ℂ))=![u,v',w] := by funext i; fin_cases i <;> rfl
    have I : (fun i => (t i : ℂ)⁻¹)=![u⁻¹,v'⁻¹,w⁻¹] := by funext i; fin_cases i <;> rfl
    rw [eval,eval,←H,←I]
    apply negative_vertex_transition e index z v p S hs col t
    rw [H]; exact h)
  exact ⟨a,fun u v' w h => (eval false ![u,v',w]).symm.trans (ha _ _ _ h)⟩

end Baxter.XYZ.Cech
