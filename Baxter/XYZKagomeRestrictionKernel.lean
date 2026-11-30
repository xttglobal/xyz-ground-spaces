/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationRestriction

/-! The physical restriction evaluates every colouring phase, in
the full projective spinor convention. -/
noncomputable section
open Matrix
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y]

def componentImage (z : ℝ) (p : Honeycomb.Pinned x y) : Submodule ℂ (Word (Edge x y) → ℂ) :=
  (affineSpan z (x*y)).map (pullCounts p.val.val (x*y) (colour_class_card p.val))

private theorem component_le_phaseSpan (z : ℝ) (p : Honeycomb.Pinned x y) :
    componentImage z p ≤ kagomePhaseSpan x y z := by
  rw [componentImage,affineSpan,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,b,t,hp,rfl⟩,rfl⟩
  apply Submodule.subset_span
  refine ⟨p.val.val,![slope a,slope b,slope t],p.val.property,(affine_phase_iff _ _ _ _).mpr hp,?_⟩
  rw [affine_pull_product]
  congr 1
  funext e
  change slope (![a,b,t] (p.val.val e)) = ![slope a,slope b,slope t] (p.val.val e)
  generalize p.val.val e = j
  fin_cases j <;> rfl

private theorem same_colour_swap {A : Type*} [Fintype A] [DecidableEq A]
    (c : A → Fin 3) (a : Fin 3 → Spinor) (i j : A) (h : c i = c j) (s : Word A) :
    productVector (a ∘ c) s = productVector (a ∘ c) (s ∘ Equiv.swap i j) := by
  have H := Equiv.prod_comp (Equiv.swap i j) (fun k => a (c k) (s k))
  simpa [productVector,Function.comp_def,Equiv.apply_swap_eq_self h] using H.symm

/-- One symmetric moment array per normalized colouring suffices for all
projective phase products. The join allows intersections between components. -/
theorem kagomePhaseSpan_eq_component_join (z : ℝ) (hz : 0<z) :
    kagomePhaseSpan x y z = ⨆ p : Honeycomb.Pinned x y, componentImage z p := by
  apply le_antisymm _ (iSup_le (component_le_phaseSpan z))
  apply Submodule.span_le.mpr
  rintro _ ⟨c,a,hc,ha,rfl⟩
  let u : Colouring x y := ⟨c,hc⟩
  obtain ⟨⟨p,π⟩,hπ⟩ := (Honeycomb.pinColours x y).symm.surjective u
  have he (i : Edge x y) : π (p.val.val i) = c i := congrArg (fun C : Colouring x y => C.val i) hπ
  apply (le_iSup (componentImage z) p)
  rw [componentImage,← (symmetric_cube_classification z hz (x*y)
    (Nat.mul_pos (NeZero.pos x) (NeZero.pos y))).1]
  let f := honeycombFace ((0 : Cell x y),false)
  apply symmetric_reduction z p.val.val (x*y) _ f p.property
  · intro i j hij
    apply same_colour_swap
    exact (he i).symm.trans ((congrArg π hij).trans (he j))
  · apply (lift_zero_iff_rows z f _).mpr
    intro s
    have hg : productVector (a ∘ c) ∈ kagomeGround x y z :=
      kagome_span_le_ground x y z (Submodule.subset_span ⟨c,a,hc,ha,rfl⟩)
    exact funext ((mem_kagomeGround_iff_rows x y z _).mp hg ((0:Cell x y),false) s)

/-- The kernel of restriction of arbitrary ambient covectors to the
normalized components is exactly the physical colouring-span annihilator. -/
theorem normalizedRestriction_ker (z : ℝ) (hz : 0<z) :
    LinearMap.ker (normalizedRestriction x y z) = (kagomePhaseSpan x y z).dualAnnihilator := by
  ext l
  rw [LinearMap.mem_ker,Submodule.mem_dualAnnihilator,kagomePhaseSpan_eq_component_join z hz]
  constructor
  · intro hl
    change (⨆ p : Honeycomb.Pinned x y, componentImage z p) ≤ LinearMap.ker l
    apply iSup_le
    intro p v hv
    obtain ⟨w,hw,rfl⟩ := hv
    exact congrArg (fun L : Normalized x y z => L p ⟨w,hw⟩) hl
  · intro hl
    funext p
    apply LinearMap.ext
    rintro ⟨v,hv⟩
    exact hl _ ((le_iSup (componentImage z) p) ⟨v,hv,rfl⟩)

def normalizedRangeEquiv (z : ℝ) (hz : 0<z) :
    LinearMap.range (normalizedRestriction x y z) ≃ₗ[ℂ] Module.Dual ℂ (kagomePhaseSpan x y z) :=
  (normalizedRestriction x y z).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (normalizedRestriction_ker z hz)).trans
      (Subspace.quotAnnihilatorEquiv _))

theorem normalized_range_dimension (z : ℝ) (hz : 0<z) :
    Module.finrank ℂ (LinearMap.range (normalizedRestriction x y z)) =
      Module.finrank ℂ (kagomePhaseSpan x y z) := by
  rw [(normalizedRangeEquiv (x:=x) (y:=y) z hz).finrank_eq,Subspace.dual_finrank_eq]

end Baxter.XYZ.Collision
