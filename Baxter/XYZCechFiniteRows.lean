/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechChartSymbol
import Baxter.XYZCechRenumber
import Baxter.XYZCechZeroComparison
import Baxter.XYZKagomeCechCells

noncomputable section
open MvPolynomial
namespace Baxter.XYZ.Cech

variable {x y : ℕ} {n : ℕ} [NeZero x] [NeZero y]

private theorem finite_monomial_face (u : Cell x y × Bool) (j : Triple) :
    (∏ i : Edge x y, (X i : ChartRing x y) ^ (faceExponent (honeycombFace u) j i).toNat) =
      chartSite (fun _ => false) (honeycombFace u 0) j.1 *
      chartSite (fun _ => false) (honeycombFace u 1) j.2.1 *
      chartSite (fun _ => false) (honeycombFace u 2) j.2.2 := by
  classical
  let f := honeycombFace u
  let S : Finset (Edge x y) := {f 0, f 1, f 2}
  have h (i : Edge x y) (_ : i ∈ Finset.univ) (hi : i ∉ S) :
      (X i : ChartRing x y) ^ (faceExponent f j i).toNat = 1 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [faceExponent,insertFace,hi.1,hi.2.1,hi.2.2]
  change (∏ i : Edge x y, (X i : ChartRing x y) ^ (faceExponent f j i).toNat) = _
  rw [← Finset.prod_subset (Finset.subset_univ S) h]
  have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  rcases j with ⟨a,b,c⟩
  change _ = chartSite (fun _ => false) (f 0) a * chartSite (fun _ => false) (f 1) b *
    chartSite (fun _ => false) (f 2) c
  cases a <;> cases b <;> cases c <;>
    simp [S,h01,h02,h12,Ne.symm h01,Ne.symm h02,Ne.symm h12,faceExponent,insertFace,chartSite,mul_assoc]

private theorem finite_equation_single (z : ℂ) (u : Cell x y × Bool) (p : Bool)
    (k : Monomial (Edge x y)) (hk : ∀ i, 0 ≤ k i) :
    finitePolynomial (equation z (honeycombFace u) p (Finsupp.single k 1)) =
      (∏ i, (X i : ChartRing x y) ^ (k i).toNat) * chartFaceRow z (fun _ => false) u p := by
  classical
  let f := honeycombFace u
  have h (j : Triple) : (∏ i : Edge x y, (X i : ChartRing x y) ^ ((k+faceExponent f j) i).toNat) =
      (∏ i, (X i : ChartRing x y) ^ (k i).toNat) *
      ∏ i : Edge x y, (X i : ChartRing x y) ^ (faceExponent f j i).toNat := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hn : 0 ≤ faceExponent f j i := by unfold faceExponent; split <;> norm_num
    rw [Pi.add_apply,Int.toNat_add (hk i) hn,pow_add]
  simp only [equation,LinearMap.sum_apply,LinearMap.smul_apply,LinearEquiv.coe_coe,translate,
    Finsupp.domLCongr_single,Equiv.coe_addRight,map_sum,map_smul,finitePolynomial_single]
  rw [chartFaceRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,finite_monomial_face]
  simp only [Algebra.smul_def,algebraMap_eq]
  ac_rfl

theorem finite_equation_mem (z : ℂ) (u : Cell x y × Bool) (p : Bool)
    (a : Laurent (Edge x y)) (ha : a ∈ Supported {k | ∀ i, 0 ≤ k i}) :
    finitePolynomial (equation z (honeycombFace u) p a) ∈ chartFaceIdeal z (fun _ => false) := by
  let I := chartFaceIdeal (x:=x) (y:=y) z (fun _ => false)
  let L := finitePolynomial.comp (equation z (honeycombFace u) p)
  suffices inc : Supported {k : Monomial (Edge x y) | ∀ i, 0 ≤ k i} ≤
      (I.restrictScalars ℂ).comap L from inc ha
  rw [Supported,Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  change finitePolynomial (equation z (honeycombFace u) p (Finsupp.single k 1)) ∈ I
  rw [finite_equation_single z u p k hk]
  exact I.mul_mem_left _ (Ideal.subset_span ⟨(u,p),rfl⟩)

private theorem finite_cell_allowed (as : List Axis) :
    cellAllowed as (List.replicate as.length (some false)) ↔ ∀ a ∈ as, 0 ≤ a.exponent := by
  induction as with
  | nil => simp [cellAllowed]
  | cons a as ih =>
    rw [List.length_cons,List.replicate_succ]
    simp [cellAllowed,ih]

omit [NeZero x] [NeZero y] in
theorem finite_named_support (e : Fin n ≃ Edge x y) (d : LaurentIndex n) (v : (laurentColumn d).space) :
    nameLaurent e (zeroSample d v) ∈ Supported {k | ∀ i, 0 ≤ k i} := by
  apply (Finsupp.mem_supported' ℂ _).mpr
  intro k hk
  change sample d (List.replicate n (some false)) v (k ∘ e) = 0
  apply sample_cellLaurent d v _ (by simp) (k ∘ e)
  intro h
  apply hk
  have hl : (axesAt d (k ∘ e)).length = n := by simp [axesAt]
  have hall := (finite_cell_allowed (axesAt d (k ∘ e))).mp (by simpa only [hl] using h)
  intro i
  have h' := hall ⟨d (e.symm i),(k ∘ e) (e.symm i)⟩ (List.mem_ofFn.mpr ⟨e.symm i,rfl⟩)
  simpa using h'

end Baxter.XYZ.Cech
