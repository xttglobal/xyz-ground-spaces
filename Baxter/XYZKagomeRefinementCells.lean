/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRefinementSymbols
import Baxter.XYZKagomeCellLocalization
import Baxter.XYZKagomeCechCellGrading
import Baxter.XYZKagomeTwoOpenSections
import Baxter.XYZCechRenumber

noncomputable section
namespace Baxter.XYZ.Cech
open MvPolynomial

def constantVertex {T : Type*} [Zero T] (v : T) (c : SpinCell) : T :=
  if none ∈ c then 0 else v

theorem constantVertex_degree {T : Type*} [Zero T] (v : T) (c : SpinCell) (h : cellDegree c≠0) :
    constantVertex v c=0 := by
  unfold constantVertex
  apply if_pos
  by_contra hn
  exact h (by simp [cellDegree,List.count_eq_zero_of_not_mem hn])

theorem constantVertex_closed {T : Type*} [AddCommGroup T] (v : T) (c : SpinCell) :
    cellBoundary (constantVertex v) c=0 := by
  have zero (u : SpinCell) : cellBoundary (fun _ => (0:T)) u=0 := by
    induction u with
    | nil => rfl
    | cons b u ih => cases b <;> simp [cellBoundary,ih]
  induction c with
  | nil => rfl
  | cons b c ih =>
    cases b with
    | some b => simpa [cellBoundary,constantVertex] using (show cellBoundary (fun u => if none ∈ u then 0 else v) c=0 from ih)
    | none => simp [cellBoundary,constantVertex,zero]

variable {n x y : ℕ} (e : Fin n ≃ Edge x y)

private theorem chartLaurent_support (s : Bool) (p : ChartRing x y) (k : LaurentIndex n)
    (h : (chartLaurentMap e s p).coeff k≠0) : ∃ a,chartExponent e s a=k := by
  by_contra! H
  apply h
  change Finsupp.mapDomain (chartExponent e s) (AddMonoidAlgebra.coeff p) k=0
  apply Finsupp.mapDomain_of_not_mem_image_support
  rintro ⟨a,_,ha⟩
  exact H a ha

theorem finite_refined_regular (p : ChartRing x y) (c : Fin n → Option Bool) :
    (finiteLaurent e p).coeff ∈ cellLaurent (fun _ : Fin n => 1) (List.ofFn (principalCell false c)) := by
  intro k bad
  by_contra h
  obtain ⟨a,rfl⟩ := chartLaurent_support e false p k h
  apply bad
  apply (cellWeight_support _ _ _).mpr
  intro i
  cases h : c i with
  | none => simp [principalCell,h]
  | some b => cases b <;> simp [principalCell,chartExponent,cellWeight,h]

theorem reciprocal_refined_regular (p : ChartRing x y) (c : Fin n → Option Bool) :
    (reciprocalLaurent e p).coeff ∈ cellLaurent (fun _ : Fin n => 1) (List.ofFn (principalCell true c)) := by
  intro k bad
  by_contra h
  rw [reciprocalLaurent,sectionCharacter,AddMonoidAlgebra.coeff_single_mul_apply,one_mul] at h
  obtain ⟨a,ha⟩ := chartLaurent_support e true p _ h
  apply bad
  apply (cellWeight_support _ _ _).mpr
  intro i
  have he := congrFun ha i
  change -(a (e i):ℤ)= -1+k i at he
  cases h : c i with
  | none => simp [principalCell,h]
  | some b => cases b <;> simp [principalCell,cellWeight,h]; omega

theorem torus_refined_regular (d : LaurentIndex n) (p : TorusAlgebra n) :
    p.coeff ∈ cellLaurent d (List.ofFn (fun _ : Fin n => (none : Option Bool))) := by
  intro k hk
  exact (hk ((cellWeight_support d k _).mpr (fun i => ⟨by simp,by simp⟩))).elim

private theorem constantVertex_mem (d : LaurentIndex n) (c u : SpinCell) {f : TorusAlgebra n}
    (h : f.coeff ∈ cellLaurent d u) : (constantVertex f c).coeff ∈ cellLaurent d u := by
  by_cases hc : none∈c
  · simpa only [constantVertex,if_pos hc,AddMonoidAlgebra.coeff_zero] using (cellLaurent d u).zero_mem
  · simpa only [constantVertex,if_neg hc] using h

def finiteRefinedValue (f : ChartRing x y) (c : Fin n → Option Bool) :
    cellLaurent (fun _ : Fin n => 1) (List.ofFn (principalCell false c)) :=
  ⟨(constantVertex (finiteLaurent e f) (List.ofFn c)).coeff,constantVertex_mem _ _ _ (finite_refined_regular e f c)⟩

def reciprocalRefinedValue (g : ChartRing x y) (c : Fin n → Option Bool) :
    cellLaurent (fun _ : Fin n => 1) (List.ofFn (principalCell true c)) :=
  ⟨(constantVertex (reciprocalLaurent e g) (List.ofFn c)).coeff,
    constantVertex_mem _ _ _ (reciprocal_refined_regular e g c)⟩

variable [NeZero x] [NeZero y]

def overlapRefinedValue (d : LaurentIndex n) (p : SpinOverlap x y) (c : Fin n → Option Bool) :
    cellLaurent d (List.ofFn (fun _ : Fin n => (none : Option Bool))) :=
  ⟨(constantVertex (overlapLaurentMap e p) (List.ofFn c)).coeff,
    constantVertex_mem _ _ _ (torus_refined_regular d _)⟩

private def finiteBit (j : Edge x y) (b : Bool) : LaurentIndex n :=
  fun k => if e k=j then (b.toNat : ℤ) else 0

omit [NeZero x] [NeZero y] in
private theorem finite_site_character (j : Edge x y) (b : Bool) :
    chartLaurentMap e false (chartSite (fun _ => false) j b)=AddMonoidAlgebra.single (finiteBit e j b) 1 := by
  cases b with
  | false =>
    have h : finiteBit e j false=0 := by funext i; simp [finiteBit]
    rw [h]
    simp [chartSite]
    rfl
  | true =>
    simp only [chartSite,Bool.false_eq_true,if_false,chartLaurent_X]
    congr 1
    funext i
    simp [chartExponent,finiteBit,Finsupp.single_apply,eq_comm]

omit [NeZero x] [NeZero y] in
private theorem finite_bits_exponent (v : Cell x y × Bool) (j : Triple) :
    finiteBit e (honeycombFace v 0) j.1+finiteBit e (honeycombFace v 1) j.2.1+
      finiteBit e (honeycombFace v 2) j.2.2=faceExponent (numberedFace e v) j := by
  rw [←rowPower_exponent]
  funext i
  let f := honeycombFace v
  have h10 : f 0≠f 1 := f.injective.ne (by decide)
  have h20 : f 0≠f 2 := f.injective.ne (by decide)
  have h21 : f 1≠f 2 := f.injective.ne (by decide)
  by_cases h0 : e i=f 0
  · simp [finiteBit,rowPower,←show f=honeycombFace v from rfl,h0,h10,h20]
  by_cases h1 : e i=f 1
  · simp [finiteBit,rowPower,←show f=honeycombFace v from rfl,h1,h10.symm,h21]
  by_cases h2 : e i=f 2
  · simp [finiteBit,rowPower,←show f=honeycombFace v from rfl,h2,h20.symm,h21.symm]
  · simp [finiteBit,rowPower,←show f=honeycombFace v from rfl,h0,h1,h2]

omit [NeZero x] [NeZero y] in
theorem finite_row_polynomial (z : ℂ) (i : PhysicalRowIndex x y) : chartLaurentMap e false (rowAt x y z false i) =
    ∑ j : Triple,AddMonoidAlgebra.single (faceExponent (numberedFace e i.1) j) (rows z i.2 j) := by
  rw [rowAt,chartFaceRow,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul,finite_site_character,AddMonoidAlgebra.single_mul_single,one_mul,finite_bits_exponent]
  rw [show chartLaurentMap e false (C (rows z i.2 j))=AddMonoidAlgebra.single 0 (rows z i.2 j) from
    (chartLaurentMap e false).commutes (rows z i.2 j)]
  rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]

omit [NeZero x] [NeZero y] in
/-- Multiplication by the localized face row equals the signed
Čech model's trilinear Laurent operator before taking any quotient. -/
theorem refined_row_equation (z : ℂ) (i : PhysicalRowIndex x y) (t : TorusAlgebra n) :
    (t*chartLaurentMap e false (rowAt x y z false i)).coeff=equation z (numberedFace e i.1) i.2 t.coeff := by
  rw [mul_comm,finite_row_polynomial,Finset.sum_mul]
  ext k
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,equation_coeff,AddMonoidAlgebra.coeff_single_mul_apply]
  simp only [sub_eq_add_neg,add_comm]

/-- Raw finite, reciprocal, and overlap entries have cubical degree zero.
They lie in the spin-weight modules on the localized cells and obey the
physical degree-one Koszul transition on every common torus. -/
theorem refined_transition (z : ℂ) (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y)
    (h : (physicalTwoOpen x y z 1).totalD (twoOpenRepresentative x y z f g p)=0)
    (c : SpinCell) :
    constantVertex (reciprocalLaurent e g) c-constantVertex (finiteLaurent e f) c =
      ∑ i,constantVertex (overlapLaurentMap e (p i)) c*chartLaurentMap e false (rowAt x y z false i) := by
  by_cases hc : none∈c
  · simp [constantVertex,hc]
  · simpa only [constantVertex,if_neg hc] using closed_laurent_transition e z f g p h

theorem refined_cocycle (z : ℂ) (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y)
    (h : (physicalTwoOpen x y z 1).totalD (twoOpenRepresentative x y z f g p)=0) (c : SpinCell) :
    (constantVertex (reciprocalLaurent e g) c).coeff-(constantVertex (finiteLaurent e f) c).coeff =
      ∑ i,equation z (numberedFace e i.1) i.2 (constantVertex (overlapLaurentMap e (p i)) c).coeff := by
  have ht := congrArg AddMonoidAlgebra.coeff (refined_transition e z f g p h c)
  simpa only [AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_sum,refined_row_equation] using ht

theorem refined_endpoint (f : ChartRing x y) :
    finitePolynomial (nameLaurent e (constantVertex (finiteLaurent e f) (List.replicate n (some false))).coeff)=f := by
  classical
  have hc : (none : Option Bool)∉List.replicate n (some false) := by simp
  simp only [constantVertex,if_neg hc,finiteLaurent]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simpa only [map_add,AddMonoidAlgebra.coeff_add] using congrArg₂ (·+·) hf hg
  | single a r =>
    rw [chartLaurent_single]
    let k := chartExponent e false a
    have hk : namePower e k = fun j => (a j:ℤ) := by funext j; simp [namePower,k,chartExponent]
    change finitePolynomial ((Finsupp.domLCongr (namePower e)) (Finsupp.single k r))=_
    rw [Finsupp.domLCongr_single,hk]
    have scale : Finsupp.single (fun j => (a j:ℤ)) r = r • Finsupp.single (fun j => (a j:ℤ)) (1:ℂ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [scale,map_smul,finitePolynomial_single]
    change r • (∏ j, (X j : ChartRing x y)^((a j:ℤ).toNat)) = MvPolynomial.monomial a r
    rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype a _ (fun _ => pow_zero _)]
    simp [Algebra.smul_def]

/-- Every Taylor-compatible tuple supplies a refined relative cocycle,
with its original finite physical component classes at the ambient vertex. -/
theorem normalized_refined_input [Fact (1<x)] [Fact (1<y)] {z : ℝ} (hz : 0<z) (h1 : z<1)
    {a : Fin 4 → ℂ} (ha : Function.Injective a) (A : ∀ k,Collision.Arc z (a k))
    (l : Collision.Normalized x y z) (hl : l∈LinearMap.ker (Collision.obstructionMap x y z hz A)) :
    ∃ (f g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y),
      (physicalTwoOpen x y z 1).totalD (twoOpenRepresentative x y z f g p)=0 ∧
      (∀ c : SpinCell, (constantVertex (reciprocalLaurent e g) c).coeff-(constantVertex (finiteLaurent e f) c).coeff =
        ∑ i,equation z (numberedFace e i.1) i.2 (constantVertex (overlapLaurentMap e (p i)) c).coeff) ∧
      (∀ c : Honeycomb.Pinned x y,Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c)
        (finitePolynomial (nameLaurent e (constantVertex (finiteLaurent e f) (List.replicate n (some false))).coeff)) =
        Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c) (Collision.componentSection false (l c))) := by
  obtain ⟨f,g,p,closed,hf,_⟩ := Collision.normalized_twoOpen_representatives hz h1 ha A l hl
  refine ⟨f,g,p,closed,refined_cocycle e z f g p closed,?_⟩
  simpa only [refined_endpoint e f] using hf

end Baxter.XYZ.Cech
