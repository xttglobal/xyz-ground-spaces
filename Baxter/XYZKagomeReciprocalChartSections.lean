/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationTransition
import Baxter.XYZKagomeFiniteChartSections

/-! Global normalized sections on the reciprocal spin chart.  A collision
has nonzero slopes, and the transition across that locus is the
spin-line monomial. -/
noncomputable section
open Baxter.XYZ.Honeycomb MvPolynomial
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y]

variable [Fact (1<x)] [Fact (1<y)] {z : ℝ} (hz : 0<z) (h1 : z<1)
variable {a : Fin 4 → ℂ} (ha : Function.Injective a) (A : ∀ k,Arc z (a k))

private theorem component_regular_of_zero (z : ℂ) (hn : z≠0) (u : Fin 3 → ℂ)
    (hrows : firstRow z u=0 ∧ secondRow z u=0) (hzero : ∃ j,u j=0) : Function.Injective u := by
  by_contra h
  obtain ⟨π,hπ⟩ := repeatPerm u h
  let B := u (π 0)
  let C := u (π 1)
  have shape : u ∘ π=![B,C,C] := by funext i; fin_cases i <;> first | rfl | exact hπ.symm
  have first := (ordered_row_eq z u π).1.trans hrows.1
  have second := (ordered_row_eq z u π).2.trans hrows.2
  rw [shape] at first second
  change z+B*C+C*C+C*B=0 at first
  change B+C+C+z*B*C*C=0 at second
  obtain ⟨j,hj⟩ := hzero
  obtain ⟨i,hi⟩ := π.surjective j
  have eq := congrFun shape i
  change u (π i) = _ at eq
  rw [hi,hj] at eq
  have cn : C≠0 := by intro e; apply hn; simpa [e] using first
  fin_cases i
  · have hb : B=0 := eq.symm
    rw [hb] at second
    apply cn
    linear_combination second/2
  · exact cn eq.symm
  · exact cn eq.symm

include h1 ha in
theorem reciprocal_chart_sections (l : Normalized x y z) (hl : l∈LinearMap.ker (obstructionMap x y z hz A)) :
    ∃ f : ChartRing x y, ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) true c) f =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) true c) (componentSection true (l c)) := by
  classical
  let I := componentIdeal (x:=x) (y:=y) (z:ℂ) true
  obtain ⟨f,hf⟩ := finite_chart_sections hz h1 ha A l hl
  apply component_congruences I _
  intro P hP n
  letI : P.IsMaximal := hP
  obtain ⟨t,ht⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hP
  have hker : P=RingHom.ker (aeval t).toRingHom := by
    ext f
    rw [ht,mem_vanishingIdeal_singleton_iff]
    rfl
  have point (c : Pinned x y) (hc : I c ≤ P) := (component_equations (z:ℂ) true c t).mp (hker ▸ hc)
  by_cases all : ∀ e,t e≠0
  · let S := (ChartRing x y) ⧸ P^n
    let q := Ideal.Quotient.mkₐ ℂ (P^n)
    let U (e : Edge x y) : S := q (X e)
    have unit (e : Edge x y) : IsUnit (U e) := by
      apply Ideal.Quotient.isUnit_mk_pow_of_notMem
      rw [hker]
      intro h
      exact all e (by simpa using (show aeval t (X e)=0 from h))
    let V (e : Edge x y) : S := ↑((unit e).unit⁻¹)
    have hv (e : Edge x y) : V e*U e=1 :=
      (congrArg (fun t => V e*t) (unit e).unit_spec.symm).trans (Units.inv_mul _)
    obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (rootDenominator U * aeval V f)
    refine ⟨r,fun c hc => ?_⟩
    let J := I c ⊔ P^n
    let L : S →ₐ[ℂ] (ChartRing x y) ⧸ J := { toRingHom := Ideal.Quotient.factor le_sup_right,commutes' := fun _ => rfl }
    let U' := L ∘ U
    let V' := L ∘ V
    have U_eq : aeval U' = Ideal.Quotient.mkₐ ℂ J := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      rfl
    have hv' (e : Edge x y) : V' e*U' e=1 := by simpa [U',V'] using congrArg L (hv e)
    have assn := reciprocal_component c U' V' hv' (by
      rw [U_eq]; exact fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr ((show I c ≤ J from le_sup_left) hp))
    have zero : aeval V' (f-componentSection false (l c))=0 := assn (Ideal.Quotient.eq.mp (hf c))
    rw [map_sub,sub_eq_zero] at zero
    have lhs := congrArg L hr
    change Ideal.Quotient.mk J r = L (rootDenominator U*aeval V f) at lhs
    have eval (p : ChartRing x y) : L (aeval V p)=aeval V' p := MvPolynomial.comp_aeval_apply V L p
    rw [map_mul,eval] at lhs
    have dm : L (rootDenominator U) = rootDenominator U' := by simp [rootDenominator,U']
    change Ideal.Quotient.mk J r=L (rootDenominator U)*aeval V' f at lhs
    rw [dm,zero,←componentSection_transition _ U' V' (fun e => (mul_comm _ _).trans (hv' e)),U_eq] at lhs
    exact Ideal.Quotient.eq.mp lhs.symm
  · push Not at all
    obtain ⟨e,he⟩ := all
    by_cases incident : ∃ c, I c ≤ P
    · obtain ⟨c,hc⟩ := incident
      let g := t ∘ honeycombFace (0,false)
      have reg := component_regular_of_zero (z:ℂ) (by exact_mod_cast hz.ne') g ((point c hc).1 (0,false))
        ⟨c.val.val e,((point c hc).2 e).symm.trans he⟩
      refine ⟨componentSection true (l c),fun d hd => ?_⟩
      have eq : d=c := by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        exact reg (((point d hd).2 i).symm.trans ((point c hc).2 i))
      rw [eq,sub_self]; exact Submodule.zero_mem _
    · exact ⟨0,fun c hc => False.elim (incident ⟨c,hc⟩)⟩

end Baxter.XYZ.Collision
