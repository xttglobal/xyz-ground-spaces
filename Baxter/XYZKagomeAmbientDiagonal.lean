/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRawSquare
import Baxter.XYZKagomeCubicalInduction
import Baxter.XYZKagomeRefinementCells
import Baxter.XYZKagomeCechColumns
import Baxter.XYZCechTotal
import Baxter.XYZCechZeroComparison

noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

private theorem chart_ext_length (as : List Axis) (v w : (monomialCube as).space)
    (h : ∀ c : SpinCell,c.length=as.length → chartCoefficient as c v=chartCoefficient as c w) : v=w := by
  induction as with
  | nil => exact h [] rfl
  | cons a as ih =>
    apply Subtype.ext
    exact Prod.ext (ih _ _ (fun c hc => h (some false::c) (by simp [hc])))
      (Prod.ext (ih _ _ (fun c hc => h (some true::c) (by simp [hc])))
        (ih _ _ (fun c hc => h (none::c) (by simp [hc]))))

theorem sample_ext_length {n : ℕ} {d : LaurentIndex n} {v w : (laurentColumn d).space}
    (h : ∀ c : SpinCell,c.length=n → sample d c v=sample d c w) : v=w := by
  apply DFinsupp.ext
  intro k
  exact chart_ext_length _ _ _ (fun c hc => DFunLike.congr_fun (h c (by simpa [axesAt] using hc)) k)

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ PhysicalRowIndex x y)

theorem rawTerm_read (z : ℂ) (B : RawArray n k) (s : Finset (Fin k)) (i : Fin k) (hi : i∉s) :
    (arrayTerm (rawRows e index z) B s i).coeff =
      insertionSign s i • equation z (numberedFace e (index i).1) (index i).2 (B (insert i s)).coeff := by
  rw [arrayTerm,if_neg hi,mul_assoc]
  have h : (-1:TorusAlgebra n)^(s.filter (· < i)).card=algebraMap ℂ _ (insertionSign s i) := by
    unfold insertionSign
    rw [map_pow,map_neg,map_one]
  rw [h,←Algebra.smul_def,AddMonoidAlgebra.coeff_smul,mul_comm (rawRows e index z i),rawRows,refined_row_equation]

theorem sample_raw_horizontal (z : ℂ) (v : (physicalSubsetRows e index z).family) (a : RawArray n k)
    (s : Finset (Fin k)) (c : SpinCell)
    (h : ∀ i,i∉s → sample (spinTwist e index (insert i s)) c (v (insert i s))=(a (insert i s)).coeff) :
    sample (spinTwist e index s) c ((physicalSubsetRows e index z).boundary v s)=((rawD e index z a) s).coeff := by
  rw [SubsetRows.boundary_apply,map_sum,rawD,arrayD,AddMonoidAlgebra.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈s
  · simp [hi,SubsetRows.summand,arrayTerm]
  · rw [rawTerm_read e index z a s i hi]
    simp only [SubsetRows.summand,dif_neg hi,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_smul]
    change insertionSign s i • sample _ c (rowBetween e z _ _ _ _ (spinTwist_insert e index s i hi) _) = _
    rw [sample_rowBetween,h i hi]

/-- Retaining the cubical cell of degree equal to the exterior cardinality
in each summand of a regular raw cycle gives a homogeneous physical total cycle. -/
theorem raw_ambient_cycle (z : ℂ) (a : SpinCell → RawArray n k)
    (regular : ∀ c : SpinCell,c.length=n → ∀ s,(a c s).coeff∈cellLaurent (spinTwist e index s) c)
    (closed : ∀ c : SpinCell,c.length=n → ∀ s,
      (-1:ℂ)^s.card • cellBoundary (fun t => (a t s).coeff) c+((rawD e index z (a c)) s).coeff=0) :
    ∃ u : (physicalColumns e index z).totalCycles 0,
      zeroSample (spinTwist e index ∅) (u.val 0 ∅)=(a (List.replicate n (some false)) ∅).coeff := by
  classical
  let T := physicalColumns e index z
  let val (p : ℕ) (s : Finset (Fin k)) (c : SpinCell) :=
    if s.card=p ∧ cellDegree c=(p:ℤ) then (a c s).coeff else 0
  have E (p : ℕ) (s : Finset (Fin k)) : ∃ v : (laurentColumn (spinTwist e index s)).space,
      ∀ c : SpinCell,c.length=n → sample (spinTwist e index s) c v=val p s c := by
    apply sample_onto_cells
    intro c hc
    by_cases h : s.card=p ∧ cellDegree c=(p:ℤ)
    · simpa [val,h] using regular c hc s
    · simp [val,h]
  choose u hu using E
  let U : T.Cochain := u
  have gr : T.grade 0 U := by
    intro p s
    constructor
    · apply (cell_cochains_graded _ _ _).mpr
      intro c hc hg
      change sample _ c (u p s)=0
      rw [hu p s c hc]
      simp only [add_zero] at hg
      simp [val,hg]
    · intro hs
      apply sample_ext_length
      intro c hc
      change sample _ c (u p s)=_
      rw [hu p s c hc,map_zero]
      simp [val,hs]
  have dgr : T.grade 1 (T.D U) := by simpa using T.D_grade gr
  have cycle : T.D U=0 := by
    funext p s
    by_cases hs : s.card=p
    case neg => exact (dgr p s).2 hs
    apply sample_ext_length
    intro c hc
    change sample _ c _ = sample _ c (0 : (laurentColumn (spinTwist e index s)).space)
    rw [map_zero]
    by_cases hq : cellDegree c=(p:ℤ)+1
    case neg => exact (cell_cochains_graded _ _ _).mp (dgr p s).1 c hc hq
    change sample _ c ((-1:ℂ)^p • (laurentColumn _).D (u p s)+(physicalSubsetRows e index z).boundary (u (p+1)) s)=0
    rw [map_add,map_smul,sample_cell_d _ _ _ hc]
    have v : cellBoundary (fun t => sample _ t (u p s)) c=cellBoundary (fun t => (a t s).coeff) c := by
      apply cellBoundary_congr
      intro t ht
      rw [hu p s t (ht.length.trans hc)]
      have count := ht.count
      have qt : cellDegree t=(p:ℤ) := by unfold cellDegree at hq ⊢; omega
      simp [val,hs,qt]
    rw [v,sample_raw_horizontal e index z (u (p+1)) (a c) s c]
    · simpa only [hs] using closed c hc s
    · intro i hi
      rw [hu (p+1) (insert i s) c hc]
      simp [val,Finset.card_insert_of_notMem hi,hs,hq]
  refine ⟨⟨U,gr,cycle⟩,?_⟩
  change sample _ _ (u 0 ∅)=_
  rw [hu 0 ∅ _ (by simp)]
  have count : (List.replicate n (some false)).count (none : Option Bool)=0 := List.count_eq_zero_of_not_mem (by simp)
  simp [val,cellDegree,count]

end Baxter.XYZ.Cech
