/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeComponentIdeal
import Baxter.XYZKagomeComponentSections
import Baxter.XYZKagomePhysicalAugmentation

noncomputable section
namespace Baxter.XYZ.Cech.WedgeBlock

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Projection of a chart exterior algebra onto its degree-zero summand. -/
def exteriorZero : (rows : List R) → (chart rows).wedge.block.space →ₗ[ℂ] R
  | [] => LinearMap.id
  | _::rs => (exteriorZero rs).comp (LinearMap.fst ℂ _ _)

theorem exteriorZero_zeroForm (rows : List R) (r : R) : exteriorZero rows (zeroForm rows r)=r := by
  induction rows with
  | nil => rfl
  | cons _ rs ih => exact ih

private theorem exteriorZero_scalar (rows : List R) (r : R) (a : (chart rows).wedge.block.space) :
    exteriorZero rows (((chart rows).scalar r).act a) = r*exteriorZero rows a := by
  induction rows with
  | nil => rfl
  | cons _ rs ih => exact ih a.1

private theorem exteriorZero_differential (rows : List R) (I : Ideal R) (h : ∀ r∈rows,r∈I)
    (a : (chart rows).wedge.block.space) : exteriorZero rows ((chart rows).wedge.block.D a)∈I := by
  induction rows with
  | nil => exact I.zero_mem
  | cons f fs ih =>
    change exteriorZero fs ((chart fs).wedge.block.D a.1+((chart fs).scalar f).act a.2)∈I
    rw [map_add,exteriorZero_scalar]
    exact I.add_mem (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) a.1)
      (I.mul_mem_right _ (h f List.mem_cons_self))

end Baxter.XYZ.Cech.WedgeBlock

namespace Baxter.XYZ.Collision
open Honeycomb MvPolynomial Cech Cech.WedgeBlock

variable {x y : ℕ} [NeZero x] [NeZero y] {z : ℝ}

omit [NeZero x] [NeZero y] in
private theorem phase_component_kernel (c : Pinned x y) (u v w : ℂ) (h : AffinePhase z u v w) :
    componentIdeal (z:ℂ) false c ≤ RingHom.ker (aeval (fun e => ![u,v,w] (c.val.val e))).toRingHom := by
  apply (component_equations _ _ _ _).mpr
  constructor
  · intro p
    let π := Equiv.ofBijective (fun j => c.val.val (honeycombFace p j))
      ⟨c.val.property p,Finite.surjective_of_injective (c.val.property p)⟩
    have rows := ordered_row_eq (z:ℂ) ![u,v,w] π
    exact ⟨rows.1.trans h.1,rows.2.trans h.2⟩
  · intro e
    rw [c.property]

/-- Congruence on the finite physical component detects the complete
normalized functional of an ambient covector. -/
theorem chart_class_recovers_restriction (c : Pinned x y) (f : Covector x y)
    (l : Module.Dual ℂ (affineSpan z (x*y)))
    (h : Ideal.Quotient.mk (componentIdeal (z:ℂ) false c)
      (chartAugmentation (fun _ => false) (spinSymbol f)) =
        Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false l)) :
    normalizedRestriction x y z f c=l := by
  let F := normalizedRestriction x y z f c
  apply LinearMap.ext
  rintro ⟨s,hs⟩
  change F ⟨s,hs⟩=l ⟨s,hs⟩
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨u,v,w,hp,rfl⟩ := hs
    let t (e : Edge x y) := ![u,v,w] (c.val.val e)
    have ker := phase_component_kernel c u v w hp
    have H : aeval t (chartAugmentation (fun _ => false) (spinSymbol f)-componentSection false l)=0 :=
      ker (Ideal.Quotient.eq.mp h)
    rw [map_sub,sub_eq_zero,eval_chartAugmentation,componentSection_at_phase c l u v w hp] at H
    change f (pullCounts c.val.val (x*y) (colour_class_card c.val) (affineMoments (x*y) u v w))=_
    rw [affine_pull_product]
    have chart : chartSpin (fun _ => false) t=(fun j => slope (![u,v,w] j)) ∘ c.val.val := by
      funext e b
      cases b <;> rfl
    rwa [chart] at H
  | zero => exact F.map_zero.trans l.map_zero.symm
  | add u v hu hv hU hV =>
    exact (F.map_add _ _).trans ((congrArg₂ (·+·) hU hV).trans (l.map_add _ _).symm)
  | smul k u hu hU =>
    exact (F.map_smul k _).trans ((congrArg (k • ·) hU).trans (l.map_smul k _).symm)

theorem chart_classes_recover_normalized (l : Normalized x y z) (f : Covector x y)
    (h : ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) false c)
      (chartAugmentation (fun _ => false) (spinSymbol f)) =
        Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false (l c))) :
    normalizedRestriction x y z f=l := funext fun c => chart_class_recovers_restriction c f (l c) (h c)

/-- Replacing a finite chart representative by an ambient covector modulo
the physical face rows preserves the whole normalized section. -/
theorem finite_representative_recovers_normalized (l : Normalized x y z) (f : Covector x y)
    (r : ChartRing x y)
    (hr : ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) r =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false (l c)))
    (eqn : chartAugmentation (fun _ => false) (spinSymbol f)-r∈chartFaceIdeal (z:ℂ) (fun _ => false)) :
    normalizedRestriction x y z f=l := by
  apply chart_classes_recover_normalized
  intro c
  have incl : chartFaceIdeal (z:ℂ) (fun _ => false) ≤ componentIdeal (z:ℂ) false c := le_sup_left
  exact (Ideal.Quotient.eq.mpr (incl eqn)).trans (hr c)

theorem finite_boundary_in_rows (z : ℂ) (degree : ℕ) (q : (physicalTwoOpen x y z degree).carrier) :
    exteriorZero ((rowList x y).map (rowAt x y z false)) (((physicalTwoOpen x y z degree).totalD q).1)
      ∈ chartFaceIdeal z (fun _ => false) := by
  apply exteriorZero_differential _ _ _ q.1
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact Ideal.subset_span ⟨i,rfl⟩

/-- An ambient cochain represents the Taylor tuple whenever its difference
from the lifted physical two-open representative is a total boundary. -/
theorem twoOpen_boundary_recovers_normalized (l : Normalized x y z) (f : Covector x y)
    (r g : ChartRing x y) (p : PhysicalRowIndex x y → SpinOverlap x y)
    (hr : ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) r =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false (l c)))
    (v q : (physicalTwoOpen x y (z:ℂ) 1).carrier)
    (hf : exteriorZero ((rowList x y).map (rowAt x y (z:ℂ) false)) v.1 =
      chartAugmentation (fun _ => false) (spinSymbol f))
    (h : v-twoOpenRepresentative x y (z:ℂ) r g p = (physicalTwoOpen x y (z:ℂ) 1).totalD q) :
    normalizedRestriction x y z f=l := by
  apply finite_representative_recovers_normalized l f r hr
  let rows := (rowList x y).map (rowAt x y (z:ℂ) false)
  let a : (chart rows).wedge.block.space := v.1
  have eq := congrArg (fun a : (physicalTwoOpen x y (z:ℂ) 1).carrier => exteriorZero rows a.1) h
  change exteriorZero rows (a-zeroForm rows r)=exteriorZero rows (((physicalTwoOpen x y (z:ℂ) 1).totalD q).1) at eq
  rw [map_sub,exteriorZero_zeroForm,show exteriorZero rows a=_ from hf] at eq
  rw [eq]
  exact finite_boundary_in_rows _ 1 q

end Baxter.XYZ.Collision
