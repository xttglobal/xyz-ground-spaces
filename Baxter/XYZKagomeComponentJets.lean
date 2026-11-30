/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeComponentSections
import Baxter.XYZKagomeComponentExcision

/-! An order-N congruence on a normalized branch is an order-N
congruence of polynomials modulo the affine colouring component. -/
noncomputable section
open Baxter.XYZ.Honeycomb MvPolynomial
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]
variable {z : ℝ} (hz : 0<z) (h1 : z<1) {a : Fin 4 → ℂ} (A : ∀ k, Arc z (a k))
variable {R : Type*} [CommRing R] [Algebra ℂ R]

private theorem marked_values (r : Fin 3) (k : Fin 4) :
    markedCoords A (r,k) r=(A k).singleton ∧
    markedCoords A (r,k) (r+1)=(A k).center+PowerSeries.X ∧
    markedCoords A (r,k) (r+2)=(A k).center-PowerSeries.X := by
  have neq := (by decide : ∀ j : Fin 3, j+1≠j ∧ j+2≠j ∧ j+2≠j+1) r
  simp [markedCoords,neq.1,neq.2.1,neq.2.2]

include hz h1 in
/-- The branch uniformizer is half the difference at the two repeated
root-face directions. It specializes the formal spins to the given
nilpotent deformation on every edge of that colouring. -/
theorem spinGerm_specializes_component (M : Matching x y) (k : Fin 4) (b : Mask (cycleCount M-1))
    (φ : R →ₐ[ℂ] ℂ) (units : ∀ r : R,φ r≠0 → IsUnit r) (nil : ∀ r : R,φ r=0 → IsNilpotent r)
    (t : Edge x y → R) (ht : VertexCondition (algebraMap ℂ R (z:ℂ)) t)
    (hc : ∀ e,t e=t (honeycombFace (0,false) ((branchEquiv M b).val.1.val.val e)))
    (hres : ∀ e,φ (t e)=PowerSeries.constantCoeff (spinGerm A M k e b)) :
    ∃ d : LinearMap.ker φ.toLinearMap, ∀ e,discEval (nil d.val d.property) (spinGerm A M k e b)=t e := by
  let p := (branchEquiv M b).val
  let r := p.2
  let B := t ∘ honeycombFace (0,false)
  let π := Equiv.addLeft r
  have row := ordered_row_eq (algebraMap ℂ R (z:ℂ)) B π
  let f : AffineFace (algebraMap ℂ R (z:ℂ)) :=
    ⟨B (π 0),B (π 1),B (π 2),row.1.trans (ht (0,false)).1,row.2.trans (ht (0,false)).2⟩
  have H (j : Fin 3) : φ (B j)=PowerSeries.constantCoeff (markedCoords A (r,k) j) := by
    have h := hres (honeycombFace (0,false) j)
    change φ (B j)=PowerSeries.constantCoeff (markedCoords A (r,k) (p.1.val.val (honeycombFace (0,false) j))) at h
    rwa [p.1.property] at h
  have hval := marked_values A r k
  let g : PhaseGerm φ z (a k) (PowerSeries.constantCoeff (A k).singleton) := ⟨f,by
    change φ (B (r+0))=_ ∧ φ (B (r+1))=_ ∧ φ (B (r+2))=_
    simp only [add_zero,H,hval.1,hval.2.1,hval.2.2,map_add,map_sub,PowerSeries.constantCoeff_X,
      (A k).center_at_zero,add_zero,sub_zero,and_self]⟩
  let E := phaseGermEquiv φ units nil z hz h1 (A k)
  let d := E g
  let ρ := discEval (nil d.val d.property)
  have eqn := congrArg Subtype.val (E.symm_apply_apply g)
  have hb : ρ (A k).singleton=B r := by simpa only [add_zero] using
    (show ρ (A k).singleton=B (r+0) from congrArg AffineFace.b eqn)
  have hu : ρ ((A k).center+PowerSeries.X)=B (r+1) := congrArg AffineFace.u eqn
  have hv : ρ ((A k).center-PowerSeries.X)=B (r+2) := congrArg AffineFace.v eqn
  have every (j : Fin 3) : ρ (markedCoords A (r,k) j)=B j := by
    obtain ⟨i,rfl⟩ := π.surjective j
    change ρ (markedCoords A (r,k) (r+i))=B (r+i)
    fin_cases i
    · change ρ (markedCoords A (r,k) (r+0))=B (r+0)
      rwa [add_zero,hval.1]
    · change ρ (markedCoords A (r,k) (r+1))=B (r+1)
      rwa [hval.2.1]
    · change ρ (markedCoords A (r,k) (r+2))=B (r+2)
      rwa [hval.2.2]
  exact ⟨d,fun e => (every (p.1.val.val e)).trans (hc e).symm⟩

include hz h1 in
/-- Formal branch divisibility implies a congruence in the ordinary
polynomial coordinate ring before localization. -/
theorem branch_jet_congruence (M : Matching x y) (k : Fin 4) (b : Mask (cycleCount M-1))
    (s : Bool) (P : Ideal (ChartRing x y)) [P.IsMaximal] (n : ℕ)
    (I : Ideal (ChartRing x y))
    (hI : I=componentIdeal (z:ℂ) s (branchEquiv M b).val.1)
    (t₀ : Edge x y → ℂ) (hP : P=RingHom.ker (aeval t₀).toRingHom) (hIP : I ≤ P)
    (res : ∀ e,t₀ e=PowerSeries.constantCoeff (spinGerm A M k e b))
    (f : ChartRing x y) (hf : (PowerSeries.X : Disc)^(n+1) ∣ aeval (fun e => spinGerm A M k e b) f) :
    f∈I ⊔ P^(n+1) := by
  let J := I ⊔ P^(n+1)
  let S := (ChartRing x y) ⧸ J
  let q := Ideal.Quotient.mkₐ ℂ J
  let t (e : Edge x y) : S := q (X e)
  have eq : aeval t=q := by apply MvPolynomial.algHom_ext; intro e; rw [aeval_X]
  let φ : S →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ J (aeval t₀) (fun r hr => by
    change r∈RingHom.ker (aeval t₀).toRingHom
    rw [←hP]
    exact (show J≤P from sup_le hIP (Ideal.pow_le_self (by omega))) hr)
  have units (v : S) (hv : φ v≠0) : IsUnit v := by
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective v
    exact (Ideal.Quotient.isUnit_mk_pow_of_notMem P (n:=n+1) (show u∉P from
      fun hu => hv (show u∈RingHom.ker (aeval t₀).toRingHom from hP ▸ hu))).map (Ideal.Quotient.factor (show P^(n+1) ≤ J from le_sup_right))
  have pow (v : S) (hv : φ v=0) : v^(n+1)=0 := by
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective v
    have hu : u∈P := hP.symm ▸ (show u∈RingHom.ker (aeval t₀).toRingHom from hv)
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show P^(n+1) ≤ J from le_sup_right) (Ideal.pow_mem_pow hu _))
  have all := (component_equations (z:ℂ) s (branchEquiv M b).val.1 t).mp (by
    rw [eq,←hI]
    intro u hu
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show I≤J from le_sup_left) hu))
  obtain ⟨d,hd⟩ := spinGerm_specializes_component hz h1 A M k b φ units
    (fun v h => ⟨n+1,pow v h⟩) t all.1 all.2 (fun e => by
      change aeval t₀ (X e)=_
      rw [aeval_X,res])
  let ρ : Disc →ₐ[ℂ] S :=
    { toRingHom := discEval (show IsNilpotent d.val from ⟨n+1,pow d.val d.property⟩)
      commutes' := fun c => discEval_C _ c }
  have evaluation : ρ (aeval (fun e => spinGerm A M k e b) f) = q f := by
    rw [←eq,MvPolynomial.comp_aeval_apply]
    exact congrArg (fun w : Edge x y → S => aeval w f) (funext hd)
  obtain ⟨g,hg⟩ := hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q f=0
  rw [←evaluation,hg,map_mul,map_pow,show ρ PowerSeries.X=d.val from discEval_X (show IsNilpotent d.val from ⟨n+1,pow d.val d.property⟩),pow d.val d.property,zero_mul]

end Baxter.XYZ.Collision
