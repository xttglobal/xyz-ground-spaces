/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheRegularRoots
import Baxter.XYZColourBethePopulation
import Baxter.XYZColourBetheSpectralLimit

/-! The physical evaluation has zero equal-colour R weight. The regular
finite eigenidentity extends there through its polynomial transfer row. -/
noncomputable section
open Filter Topology
namespace Baxter.XYZ.Honeycomb.Bethe

theorem betheValue_continuous (s t : ℂ) (n : ℕ) (vs ws : List ℂ) (h : RootRegular s vs ws)
    (ht : t≠0) (diff : ∀ z∈rootLabels vs ws,t^6≠z^6) : ContinuousAt (fun u => betheValue s u n vs ws) t := by
  have nzv (v) (hv : v∈vs) := h.nonzero v (Or.inl hv)
  have diffv (v) (hv : v∈vs) := diff v (Or.inl hv)
  have diffw (w) (hw : w∈ws) := diff w (Or.inr hw)
  have want : ContinuousAt (fun u => wantedProduct s u vs) t := by
    unfold wantedProduct
    apply list_product_at
    intro v hv
    apply ContinuousAt.div
    · unfold equalWeight; fun_prop
    · unfold distinctWeight; fun_prop
    · exact distinct_ratio_ne h.deformation ht (diffv v hv).symm
  have wA : ContinuousAt (fun u => vacuumFactor equalWeight s u vs) t := by
    unfold vacuumFactor
    apply list_product_at; intro v hv; unfold equalWeight; fun_prop
  have wD : ContinuousAt (fun u => vacuumFactor distinctWeight s u vs) t := by
    unfold vacuumFactor
    apply list_product_at; intro v hv; unfold distinctWeight; fun_prop
  have sa : ContinuousAt (fun u => scatteringProduct (forwardF s) u ws) t := by
    unfold scatteringProduct
    apply list_product_at
    intro w hw
    unfold forwardF
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (pow_ne_zero _ h.deformation) (sub_ne_zero.mpr (diffw w hw).symm))
  have sb : ContinuousAt (fun u => scatteringProduct (backwardF s) u ws) t := by
    unfold scatteringProduct
    apply list_product_at
    intro w hw
    unfold backwardF forwardF
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (pow_ne_zero _ h.deformation) (sub_ne_zero.mpr (diffw w hw)))
  have D := vacuumFactor_nonzero s t vs (fun v hv => distinct_ratio_ne h.deformation (nzv v hv) (diffv v hv))
  have nested := (wA.mul sa).add (wD.mul sb)
  unfold betheValue nestedValue
  apply ContinuousAt.add
  · exact ContinuousAt.mul (by unfold equalWeight; fun_prop) want
  · exact ContinuousAt.mul (by unfold distinctWeight; fun_prop) (nested.div wD D)

theorem continued_bethe_eigen (s t : ℂ) (n : ℕ) (vs ws : List ℂ) (reg : RootRegular s vs ws)
    (ht : t≠0) (diff : ∀ z∈rootLabels vs ws,t^6≠z^6)
    (roots : outerRoots s n vs ws) (nested : nestedRoots s vs ws) :
    transferOp s t (betheWave s n vs ws)=betheValue s t n vs ws • betheWave s n vs ws := by
  let H := betheWave s n vs ws
  funext ds
  have L : Tendsto (fun u => transferOp s u H ds) (𝓝[≠] t) (𝓝 (transferOp s t H ds)) :=
    (spectral_transfer s H ds).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have R : Tendsto (fun u => betheValue s u n vs ws*H ds) (𝓝[≠] t) (𝓝 (betheValue s t n vs ws*H ds)) :=
    ((betheValue_continuous s t n vs ws reg ht diff).mul (continuousAt_const (y:=H ds))).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq L R
  filter_upwards [(nhdsNE_le_cofinite t) (generic_external s vs ws reg.deformation)] with u he
  exact congrFun (regular_bethe_eigen s u n vs ws reg he roots nested) ds

theorem bethe_population_spectrum (n : ℕ) [NeZero n] (s : ℝ) (hs : 0<s) (h1 : s<1) (vs ws : List ℂ)
    (p : CarryColour → ℕ) (even : ∀ a,(p a:ZMod 2)=0)
    (reg : RootRegular (s:ℂ) vs ws) (diff : ∀ z∈rootLabels vs ws,(s:ℂ)^6≠z^6)
    (root : outerRoots (s:ℂ) n vs ws) (nested : nestedRoots (s:ℂ) vs ws)
    (witness : ∃ v : PopulationRows n p,readWave (betheWave (s:ℂ) n vs ws) v.val≠0) :
    betheValue (s:ℂ) s n vs ws/rowFactor s n∈spectrum ℂ ((crystalPopulation n p s).map Complex.ofReal) := by
  have nz : rowFactor s n≠0 := pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ reg.deformation)) reg.anisotropy)
  apply physical_population_spectrum n s hs.le h1.le p even _ _ _ nz witness
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ nz]
  exact continued_bethe_eigen s s n vs ws reg reg.deformation diff root nested

end Baxter.XYZ.Honeycomb.Bethe
