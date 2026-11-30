/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootAnalytic
import Baxter.XYZColourRootCoverBounds
import Baxter.XYZColourRootCoverTopology
import Mathlib.Topology.Maps.Proper.Basic

/-! Continuation in the compact tube of symmetric, labelled, exact finite root solutions. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Set Filter Topology
open scoped ContDiff

def rootCoverTube (m : ℕ) (R c : ℝ) : Set (RootStrip m R) :=
  {p | reflectRoots p.2 = p.2 ∧ RealRootEquations p.1.val p.2 ∧
    ∀ x, c ≤ derivativeFirst p.1.val p.2 x ∧ c ≤ derivativeSecond p.1.val p.2 x}

/-- The a posteriori estimates used by continuation are pointwise statements at roots.
They do not require a branch or a solution at any specified positive parameter. -/
def RootCoverRegular (m : ℕ) (R c : ℝ) : Prop :=
  ∀ p ∈ rootCoverTube m R c,
    (∀ x, 2*c ≤ derivativeFirst p.1.val p.2 x ∧ 2*c ≤ derivativeSecond p.1.val p.2 x) ∧
      (fderiv ℝ (rootResidual p.1.val) p.2).IsInvertible

theorem rootCoverTube_compact {m : ℕ} (hm : 0<m) {R c : ℝ} (hR : 0≤R) (h1 : R<1)
    (hc : 0<c) : IsCompact (rootCoverTube m R c) := by
  let rr (p : RootStrip m R) := rootResidual p.1.val p.2
  have cr : Continuous rr := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := rootResidual_analytic_abs p.1.val p.2 (by
      rw [abs_of_nonneg p.1.property.1]; exact p.1.property.2.trans_lt h1)
    let f (q : RootStrip m R) : ℝ × Roots m := (q.1.val,q.2)
    have cf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (h.continuousAt.comp (f:=f) (cf.continuousAt (x:=p)) :
      ContinuousAt ((Function.uncurry (rootResidual (m:=m))) ∘ f) p)
  have reflectionClosed : IsClosed {p : RootStrip m R | reflectRoots p.2 = p.2} :=
    isClosed_eq (continuous_reflectRoots.comp continuous_snd) continuous_snd
  have zeros : IsClosed {p : RootStrip m R | RealRootEquations p.1.val p.2} := by
    simp_rw [←zero_rootResidual_iff hm]
    exact isClosed_eq cr continuous_const
  have ⟨A,B⟩ := continuous_strip_derivatives (m:=m) hR h1
  have closedDer : IsClosed {p : RootStrip m R | ∀ x,
      c ≤ derivativeFirst p.1.val p.2 x ∧ c ≤ derivativeSecond p.1.val p.2 x} := by
    rw [setOf_forall]
    apply isClosed_iInter
    intro x
    have emb : Continuous (fun p : RootStrip m R => (p,x)) := continuous_id.prodMk continuous_const
    exact (isClosed_le continuous_const (A.comp emb)).inter (isClosed_le continuous_const (B.comp emb))
  have closedTube : IsClosed (rootCoverTube m R c) := reflectionClosed.inter (zeros.inter closedDer)
  let L : Roots m := (fun _ => -(π/2), fun _ => -(π/2))
  let U : Roots m := (fun _ => π/2, fun _ => π/2)
  apply (isCompact_univ.prod (isCompact_Icc (a:=L) (b:=U))).of_isClosed_subset closedTube
  intro p hp
  obtain ⟨a,b⟩ := labelled_roots_in_box hm p.1.property.1 (p.1.property.2.trans_lt h1)
    hp.1 hp.2.1 (fun x => ⟨hc.trans_le (hp.2.2 x).1,hc.trans_le (hp.2.2 x).2⟩)
  exact ⟨mem_univ _,⟨⟨fun i => (a i).1.le,fun i => (b i).1.le⟩,
    ⟨fun i => (a i).2.le,fun i => (b i).2.le⟩⟩⟩

theorem rootCoverTube_isProperMap {m : ℕ} (hm : 0<m) {R c : ℝ} (hR : 0≤R) (h1 : R<1)
    (hc : 0<c) : IsProperMap (fun p : rootCoverTube m R c => p.val.1) := by
  letI : CompactSpace (rootCoverTube m R c) :=
    isCompact_iff_compactSpace.mp (rootCoverTube_compact hm hR h1 hc)
  exact (continuous_fst.comp continuous_subtype_val).isProperMap

/-- Reflection of the implicit solution is a nearby solution to the same labelled equations,
so local uniqueness preserves the reflection at both ends of the parameter interval. -/
theorem rootCoverTube_localHomeomorph {m : ℕ} (hm : 0<m) {R c : ℝ} (hR : 0≤R) (h1 : R<1)
    (hc : 0<c) (regular : RootCoverRegular m R c) :
    IsLocalHomeomorph (fun p : rootCoverTube m R c => p.val.1) := by
  apply localHomeomorph_of_implicit_graphs
  intro p
  let b := p.val.1
  let w := p.val.2
  let F := Function.uncurry (rootResidual (m:=m))
  have symm : reflectRoots w=w := p.property.1
  have zero : F (b.val,w)=0 := (zero_rootResidual_iff hm _ _).mpr p.property.2.1
  have abs1 : |b.val|<1 := by rw [abs_of_nonneg b.property.1]; exact b.property.2.trans_lt h1
  have smooth : ContDiffAt ℝ ω F (b.val,w) := (rootResidual_analytic_abs _ _ abs1).contDiffAt
  have nonzero : (ω : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨strict,inv⟩ := regular p.val p.property
  have invert : (fderiv ℝ F (b.val,w) ∘L ContinuousLinearMap.inr ℝ ℝ (Roots m)).IsInvertible := by
    rw [←rootResidual_partial b.val w abs1]; exact inv
  let ψ := smooth.implicitFunction nonzero invert
  let g (s : Icc (0:ℝ) R) := ψ s.val
  have point : ψ b.val = w := smooth.implicitFunction_apply_self nonzero invert
  have lim : Tendsto g (𝓝 b) (𝓝 w) := by
    rw [←point]
    exact (smooth.contDiffAt_implicitFunction nonzero invert).continuousAt.tendsto.comp continuous_subtype_val.continuousAt
  have chartLim : Tendsto (fun s => (s,g s)) (𝓝 b) (𝓝 p.val) := tendsto_id.prodMk_nhds lim
  have solves : ∀ᶠ s : Icc (0:ℝ) R in 𝓝 b, F (s.val,g s)=0 := by
    simpa only [zero] using continuous_subtype_val.continuousAt.tendsto.eventually
      (smooth.eventually_apply_implicitFunction nonzero invert)
  have reflectedLim : Tendsto (fun s : Icc (0:ℝ) R => (s.val,reflectRoots (g s))) (𝓝 b) (𝓝 (b.val,w)) := by
    have l := continuous_reflectRoots.continuousAt.tendsto.comp lim
    rw [symm] at l
    exact continuous_subtype_val.continuousAt.tendsto.prodMk_nhds l
  have unique := smooth.eventually_apply_eq_iff_implicitFunction nonzero invert
  have reflects : ∀ᶠ s : Icc (0:ℝ) R in 𝓝 b, reflectRoots (g s)=g s := by
    filter_upwards [solves,reflectedLim.eventually unique] with s hs hu
    apply (hu.mp _).symm
    rw [zero]
    exact (zero_rootResidual_iff hm _ _).mpr (reflected_root_equations ((zero_rootResidual_iff hm _ _).mp hs))
  have interiorBounds := eventually_strip_derivatives hR h1 p.val (c:=c) (fun t =>
    ⟨by linarith [(strict t).1],by linarith [(strict t).2]⟩)
  refine ⟨g,chartLim,?_,?_⟩
  · filter_upwards [reflects,solves,chartLim.eventually interiorBounds] with s hs he hd
    exact ⟨hs,(zero_rootResidual_iff hm _ _).mp he,hd⟩
  · have embed : Continuous (fun q : rootCoverTube m R c => (q.val.1.val,q.val.2)) :=
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp continuous_subtype_val)
    filter_upwards [embed.continuousAt.tendsto.eventually unique] with q hq
    apply hq.mp
    rw [zero]
    exact (zero_rootResidual_iff hm _ _).mpr q.property.2.1

theorem rootCoverTube_isCoveringMap {m : ℕ} (hm : 0<m) {R c : ℝ} (hR : 0≤R) (h1 : R<1)
    (hc : 0<c) (regular : RootCoverRegular m R c) :
    IsCoveringMap (fun p : rootCoverTube m R c => p.val.1) := by
  letI : CompactSpace (rootCoverTube m R c) :=
    isCompact_iff_compactSpace.mp (rootCoverTube_compact hm hR h1 hc)
  exact isLocalHomeomorph_iff_isCoveringMap.mp (rootCoverTube_localHomeomorph hm hR h1 hc regular)

/-- A branch through the centered crystal with its exact equations, uniform derivative margin,
and nonsingular root Jacobian on the closed deformation interval. -/
structure SymmetricRootBranch (m : ℕ) (R c : ℝ) (hR : 0≤R) where
  roots : C(Icc (0:ℝ) R,Roots m)
  crystal : roots ⟨0,le_rfl,hR⟩=(center,center)
  reflects : ∀ b,reflectRoots (roots b)=roots b
  equations : ∀ b : Icc (0:ℝ) R,RealRootEquations b.val (roots b)
  margin : ∀ (b : Icc (0:ℝ) R) (t : ℝ),2*c≤derivativeFirst b.val (roots b) t ∧ 2*c≤derivativeSecond b.val (roots b) t
  regular : ∀ b : Icc (0:ℝ) R,(fderiv ℝ (rootResidual b.val) (roots b)).IsInvertible

theorem root_cover_branch {m : ℕ} (hm : 0<m) {R c : ℝ} (hR : 0≤R) (h1 : R<1)
    (hc : 0<c) (hc' : c≤1/12) (regular : RootCoverRegular m R c) :
    Nonempty (SymmetricRootBranch m R c hR) := by
  let b : Icc (0:ℝ) R := ⟨0,le_rfl,hR⟩
  let w : Roots m := (center,center)
  have init : crystalBranch hm (r:=0) le_rfl (by norm_num)=w := crystalBranch_zero hm
  have symm : reflectRoots w=w := init ▸ crystalBranch_reflects hm (r:=0) le_rfl (by norm_num)
  have eqs : RealRootEquations 0 w := init ▸ crystalBranch_equations hm (r:=0) le_rfl (by norm_num)
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have counts (t : ℝ) : derivativeFirst 0 w t=2/3 ∧ derivativeSecond 0 w t=1/3 := by
    have K (x : ℝ) : phaseKernel 0 x=1 := by simp [phaseKernel]
    constructor
    · simp [derivativeFirst,K]; field_simp [mp]; ring
    · simp [derivativeSecond,K]; field_simp [mp]; ring
  let e : rootCoverTube m R c := ⟨(b,w),symm,eqs,fun t =>
    ⟨by change c≤derivativeFirst 0 w t; linarith [(counts t).1],
     by change c≤derivativeSecond 0 w t; linarith [(counts t).2]⟩⟩
  obtain ⟨s,start,lifts⟩ := section_of_interval_cover hR (rootCoverTube_isCoveringMap hm hR h1 hc regular) e rfl
  let W : C(Icc (0:ℝ) R,Roots m) := ⟨fun z => (s z).val.2,continuous_snd.comp (continuous_subtype_val.comp s.continuous)⟩
  have tube (z : Icc (0:ℝ) R) : (z,W z) ∈ rootCoverTube m R c := by
    have h := (s z).property
    have fst : (s z).val.1=z := lifts z
    exact (show (s z).val=(z,W z) from Prod.ext fst rfl) ▸ h
  refine ⟨⟨W,?_,fun z => (tube z).1,fun z => (tube z).2.1,fun z => (regular _ (tube z)).1,
    fun z => (regular _ (tube z)).2⟩⟩
  exact congrArg (fun p : rootCoverTube m R c => p.val.2) start

theorem SymmetricRootBranch.labels {m : ℕ} {R c : ℝ} {hR : 0≤R} (W : SymmetricRootBranch m R c hR)
    (hm : 0<m) (b : Icc (0:ℝ) R) :
    (∀ i,countFirst b.val (W.roots b) ((W.roots b).1 i)=countFirst b.val (W.roots b) (-(π/2))+
      ((i.val:ℝ)+1/2)*(π/(3*m))) ∧
    (∀ i,countSecond b.val (W.roots b) ((W.roots b).2 i)=countSecond b.val (W.roots b) (-(π/2))+
      ((i.val:ℝ)+1/2)*(π/(3*m))) := counts_labels hm (W.reflects b) (W.equations b)

theorem SymmetricRootBranch.ordered {m : ℕ} {R c : ℝ} {hR : 0≤R} (W : SymmetricRootBranch m R c hR)
    (b : Icc (0:ℝ) R) : StrictMono (W.roots b).1 ∧ StrictMono (W.roots b).2 := by
  letI : PreconnectedSpace (Icc (0:ℝ) R) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact branch_sorted _ W.roots W.roots.continuous _ W.crystal W.equations b

/-- A two-sided analytic representative of the lifted roots around any parameter, including
the endpoints, with agreement in the relative neighborhood of the original interval. -/
theorem SymmetricRootBranch.analytic_germ {m : ℕ} {R c : ℝ} {hR : 0≤R}
    (W : SymmetricRootBranch m R c hR) (hm : 0<m) (h1 : R<1) (b : Icc (0:ℝ) R) :
    ∃ g : ℝ → Roots m, AnalyticAt ℝ g b.val ∧ g b.val=W.roots b ∧
      (∀ᶠ s in 𝓝 b.val, RealRootEquations s (g s)) ∧
      ∀ᶠ s : Icc (0:ℝ) R in 𝓝 b, g s.val=W.roots s := by
  let F := Function.uncurry (rootResidual (m:=m))
  let w := W.roots b
  have abs1 : |b.val|<1 := by rw [abs_of_nonneg b.property.1]; exact b.property.2.trans_lt h1
  have smooth : ContDiffAt ℝ ω F (b.val,w) := (rootResidual_analytic_abs _ _ abs1).contDiffAt
  have pos : (ω : WithTop ℕ∞)≠0 := by simp
  have inv : (fderiv ℝ F (b.val,w) ∘L ContinuousLinearMap.inr ℝ ℝ (Roots m)).IsInvertible := by
    rw [←rootResidual_partial b.val w abs1]; exact W.regular b
  have zero : F (b.val,w)=0 := (zero_rootResidual_iff hm _ _).mpr (W.equations b)
  refine ⟨smooth.implicitFunction pos inv,(smooth.contDiffAt_implicitFunction pos inv).analyticAt,
    smooth.implicitFunction_apply_self pos inv,?_,?_⟩
  · filter_upwards [smooth.eventually_apply_implicitFunction pos inv] with s hs
    exact (zero_rootResidual_iff hm _ _).mp (hs.trans zero)
  · have h := (continuous_subtype_val.prodMk W.roots.continuous).continuousAt (x:=b)
    filter_upwards [h.tendsto.eventually (smooth.eventually_apply_eq_iff_implicitFunction pos inv)] with s hs
    exact hs.mp (((zero_rootResidual_iff hm _ _).mpr (W.equations s)).trans zero.symm)

/-- Any continuous solution along a connected parameter space that meets the regular branch
agrees everywhere with its pullback. Reflection and positivity of the comparison family are
consequences of this identity. -/
theorem SymmetricRootBranch.unique_along {m : ℕ} {R c : ℝ} {hR : 0≤R}
    (W : SymmetricRootBranch m R c hR) (hm : 0<m) (h1 : R<1)
    {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] (r : C(A,Icc (0:ℝ) R))
    (v : C(A,Roots m)) (eqs : ∀ x, RealRootEquations (r x).val (v x))
    (a : A) (start : v a=W.roots (r a)) : ∀ x, v x=W.roots (r x) := by
  let S : Set A := {x | v x=W.roots (r x)}
  have closedS : IsClosed S := isClosed_eq v.continuous (W.roots.continuous.comp r.continuous)
  have openS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    let b := r x
    let w := W.roots b
    have eq : v x=w := hx
    let F := Function.uncurry (rootResidual (m:=m))
    have abs1 : |b.val|<1 := by rw [abs_of_nonneg b.property.1]; exact b.property.2.trans_lt h1
    have smooth : ContDiffAt ℝ ω F (b.val,w) := (rootResidual_analytic_abs _ _ abs1).contDiffAt
    have inv : (fderiv ℝ F (b.val,w) ∘L ContinuousLinearMap.inr ℝ ℝ (Roots m)).IsInvertible := by
      rw [←rootResidual_partial b.val w abs1]; exact W.regular b
    have chart := smooth.eventually_apply_eq_iff_implicitFunction (by simp) inv
    have cr := continuous_subtype_val.comp r.continuous
    have Lv : Tendsto (fun t => ((r t).val,v t)) (𝓝 x) (𝓝 (b.val,w)) := by
      rw [←eq]; exact (cr.prodMk v.continuous).continuousAt
    have Lw : Tendsto (fun t => ((r t).val,W.roots (r t))) (𝓝 x) (𝓝 (b.val,w)) :=
      (cr.prodMk (W.roots.continuous.comp r.continuous)).continuousAt
    have zero : F (b.val,w)=0 := (zero_rootResidual_iff hm _ _).mpr (W.equations b)
    filter_upwards [Lv.eventually chart,Lw.eventually chart] with t hv hw
    exact (hv.mp (((zero_rootResidual_iff hm _ _).mpr (eqs t)).trans zero.symm)).symm.trans
      (hw.mp (((zero_rootResidual_iff hm _ _).mpr (W.equations (r t))).trans zero.symm))
  have allS := (show IsClopen S from ⟨closedS,openS⟩).eq_univ ⟨a,start⟩
  intro x
  exact (allS.symm ▸ (mem_univ x) : x∈S)

/-- On the overlap with the finite contraction regime the lift is the original crystal branch. -/
theorem SymmetricRootBranch.eq_crystalBranch {m : ℕ} {R c : ℝ} {hR : 0≤R}
    (W : SymmetricRootBranch m R c hR) (hm : 0<m) (h1 : R<1)
    (b : Icc (0:ℝ) R) (hb : b.val≤1/17) :
    W.roots b=crystalBranch hm b.property.1 hb := by
  let A := Icc (0:ℝ) b.val
  letI : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let r : C(A,Icc (0:ℝ) R) :=
    ⟨fun x => ⟨x.val,x.property.1,x.property.2.trans b.property.2⟩,continuous_subtype_val.subtype_mk _⟩
  let j : C(A,SmallDeformation) :=
    ⟨fun x => ⟨x.val,x.property.1,x.property.2.trans hb⟩,continuous_subtype_val.subtype_mk _⟩
  let v : C(A,Roots m) := ⟨fun x => crystalBranch hm (j x).property.1 (j x).property.2,
    (crystalBranch_continuous hm).comp j.continuous⟩
  let a : A := ⟨0,le_rfl,b.property.1⟩
  have start : v a=W.roots (r a) := (crystalBranch_zero hm).trans W.crystal.symm
  exact (W.unique_along hm h1 r v (fun x => crystalBranch_equations hm (j x).property.1 (j x).property.2)
    a start ⟨b.val,b.property.1,le_rfl⟩).symm

end Baxter.XYZ.Honeycomb.Bethe
