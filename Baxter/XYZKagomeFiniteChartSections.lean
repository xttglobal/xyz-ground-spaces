/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeComponentJets

/-! Every normalized tuple satisfying the physical Taylor conditions
extends to an ordinary polynomial on the all-finite spin chart. -/
noncomputable section
open Baxter.XYZ.Honeycomb MvPolynomial PowerSeries
namespace Baxter.XYZ.Collision

private theorem arc_constants {z a : ℂ} (p : Arc z a) :
    z+constantCoeff p.singleton*a+a*a+a*constantCoeff p.singleton=0 ∧
      constantCoeff p.singleton+a+a+z*constantCoeff p.singleton*a*a=0 := by
  constructor
  · simpa only [map_add,map_mul,map_sub,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,p.center_at_zero,add_zero,
      sub_zero,map_zero] using congrArg (PowerSeries.constantCoeff (R:=ℂ)) p.first
  · simpa only [map_add,map_mul,map_sub,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,p.center_at_zero,add_zero,
      sub_zero,map_zero] using congrArg (PowerSeries.constantCoeff (R:=ℂ)) p.second

private theorem mark_for_repeated {z : ℝ} (hz : 0<z) (h1 : z<1) {a : Fin 4 → ℂ}
    (ha : Function.Injective a) (A : ∀ k,Arc z (a k)) {B C : ℂ}
    (F : (z:ℂ)+B*C+C*C+C*B=0) (G : B+C+C+(z:ℂ)*B*C*C=0) :
    ∃ k, a k=C ∧ constantCoeff (A k).singleton=B := by
  let eqn (t : ℂ) := (z:ℂ)*t^4+((z:ℂ)^2-3)*t^2+z=0
  have eq_of {u v : ℂ} (f : (z:ℂ)+u*v+v*v+v*u=0) (g : u+v+v+(z:ℂ)*u*v*v=0) : eqn v := by
    dsimp [eqn]
    linear_combination (1+(z:ℂ)*v^2)*f-2*v*g
  obtain ⟨t,_,_,ht⟩ := four_repeated_slopes z hz h1
  choose j hj using fun i => (ht (a i)).mp (eq_of (arc_constants (A i)).1 (arc_constants (A i)).2)
  have ij : Function.Injective j := fun i v he => ha ((hj i).trans ((congrArg (fun q => (t q:ℂ)) he).trans (hj v).symm))
  obtain ⟨q,hq⟩ := (ht C).mp (eq_of F G)
  obtain ⟨k,hk⟩ := (Finite.surjective_of_injective ij) q
  have hC : a k=C := (hj k).trans ((congrArg (fun q => (t q:ℂ)) hk).trans hq.symm)
  refine ⟨k,hC,?_⟩
  have h : (z:ℂ)+constantCoeff (A k).singleton*C+C*C+C*constantCoeff (A k).singleton=0 :=
    (congrArg (fun q : ℂ => (z:ℂ)+constantCoeff (A k).singleton*q+q*q+q*constantCoeff (A k).singleton)
      hC.symm).trans (arc_constants (A k)).1
  have nz : C≠0 := by rintro rfl; simp [show (z:ℂ) ≠ 0 by exact_mod_cast hz.ne'] at F
  apply mul_left_cancel₀ (mul_ne_zero (show (2:ℂ)≠0 by norm_num) nz)
  linear_combination h-F

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]
variable {z : ℝ} (hz : 0<z) (h1 : z<1) {a : Fin 4 → ℂ} (ha : Function.Injective a) (A : ∀ k,Arc z (a k))

include h1 ha in
/-- Excision for the physical row scheme on its finite affine chart. -/
theorem finite_chart_sections (l : Normalized x y z) (hl : l∈LinearMap.ker (obstructionMap x y z hz A)) :
    ∃ f : ChartRing x y, ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) f =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false (l c)) := by
  classical
  let I := componentIdeal (x:=x) (y:=y) (z:ℂ) false
  apply component_congruences I _
  intro P hP N
  letI : P.IsMaximal := hP
  cases N with
  | zero => exact ⟨0,fun i _ => by simp⟩
  | succ n =>
    obtain ⟨t,ht⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hP
    have hker : P=RingHom.ker (aeval t).toRingHom := by
      ext f
      rw [ht,mem_vanishingIdeal_singleton_iff]
      rfl
    have point (c : Pinned x y) (hc : I c ≤ P) := (component_equations (z:ℂ) false c t).mp (hker ▸ hc)
    by_cases incident : ∃ c, I c ≤ P
    · obtain ⟨c,hc⟩ := incident
      let g := t ∘ honeycombFace (0,false)
      by_cases reg : Function.Injective g
      · refine ⟨componentSection false (l c),fun d hd => ?_⟩
        have eq : d=c := by
          apply Subtype.ext
          apply Subtype.ext
          funext e
          exact reg (((point d hd).2 e).symm.trans ((point c hc).2 e))
        rw [eq,sub_self]
        exact Submodule.zero_mem _
      · obtain ⟨π,hπ⟩ := repeatPerm g reg
        let r := π 0
        let u := g (π 1)
        let B := g r
        have shape : g ∘ π=![B,u,u] := by
          funext j
          fin_cases j <;> first | rfl | exact hπ.symm
        have first := (ordered_row_eq (z:ℂ) g π).1.trans ((point c hc).1 (0,false)).1
        have second := (ordered_row_eq (z:ℂ) g π).2.trans ((point c hc).1 (0,false)).2
        rw [shape] at first second
        obtain ⟨k,hk,hB⟩ := mark_for_repeated hz h1 ha A first second
        change a k=u at hk
        change constantCoeff (A k).singleton=B at hB
        have distinct : B≠u := fun e => (A k).distinct (hB.trans (e.trans hk.symm))
        have vals (j : Fin 3) : g j=if j=r then B else u := by
          obtain ⟨i,rfl⟩ := π.surjective j
          have he := congrFun shape i
          change g (π i)=_ at he
          simp only [r,Equiv.apply_eq_iff_eq]
          fin_cases i <;> simpa using he
        let M := colourClass c.val r
        obtain ⟨f,hf⟩ := componentSection_collision_jets hz A l hl M k (n+1)
        refine ⟨f,fun d hd => ?_⟩
        have same : colourClass d.val r=M := by
          apply Subtype.ext
          ext e
          rw [mem_colourClass,show M=colourClass c.val r from rfl,mem_colourClass]
          have he : g (d.val.val e)=g (c.val.val e) :=
            ((point d hd).2 e).symm.trans ((point c hc).2 e)
          rw [vals,vals] at he
          by_cases hD : d.val.val e=r <;> by_cases hC : c.val.val e=r <;> simp_all
        let p : Incidence M := ⟨(d,r),same⟩
        let b := (branchEquiv M).symm p
        have eq : (branchEquiv M b).val=(d,r) := congrArg Subtype.val ((branchEquiv M).apply_symm_apply p)
        have hc' : (branchEquiv M b).val.1=d := congrArg Prod.fst eq
        have hres (e : Edge x y) : t e=constantCoeff (spinGerm A M k e b) := by
          rw [(point d hd).2 e]
          change g (d.val.val e) = constantCoeff (markedCoords A ((branchEquiv M b).val.2,k) ((branchEquiv M b).val.1.val.val e))
          rw [eq,marked_constant,vals]
          exact congrArg₂ (fun v w : ℂ => if d.val.val e=r then v else w) hB.symm hk.symm
        apply branch_jet_congruence hz h1 A M k b false P n (I d) (by rw [hc']) t hker hd hres
        simpa only [hc'] using hf b
    · exact ⟨0,fun c hc => False.elim (incident ⟨c,hc⟩)⟩

end Baxter.XYZ.Collision
