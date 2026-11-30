/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPerronContinuation
import Baxter.XYZColourPressureBound

noncomputable section
open Matrix Set Filter
open scoped Topology
namespace Baxter.XYZ.Honeycomb

private theorem real_unit_eigen {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (q : ℝ)
    (h : (q:ℂ)∈spectrum ℂ (A.map Complex.ofReal)) :
    ∃ v : Perron.UnitWave I,A *ᵥ v.val=q • v.val := by
  change Complex.ofRealHom q∈spectrum ℂ (A.map Complex.ofRealHom) at h
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Matrix.charpoly_map A Complex.ofRealHom] at h
  have hr := Matrix.mem_spectrum_of_isRoot_charpoly (h.of_map Complex.ofReal_injective)
  rw [←Matrix.spectrum_toLin'] at hr
  obtain ⟨f,hf⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hr).exists_hasEigenvector
  let c := ‖f‖⁻¹
  have hn : ‖f‖≠0 := norm_ne_zero_iff.mpr hf.2
  refine ⟨⟨c • f,mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
  · simp [c,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),hn]
  · change A *ᵥ (c • f)=q • c • f
    rw [Matrix.mulVec_smul,show A *ᵥ f=q • f from hf.apply_eq_smul,smul_comm c q]

private theorem cut_fixed (k : ℕ) [NeZero (3*k)] (v : BalancedCut k → ℝ)
    (h : crystalPopulation (3*k) (fun _ => k) 0 *ᵥ v=v) :
    ∃ c,∀ i,v i=if i.val=phaseWord k (i.val 0) then c else 0 := by
  classical
  have step (a : Fin 3) : v (crystallineCut k (a-1))=v (crystallineCut k a) := by
    have e := congrFun h (crystallineCut k a)
    change (∑ j : BalancedCut k,crystalTransfer (3*k) 0 (phaseWord k a) j.val*v j)=_ at e
    have eq (j : BalancedCut k) : j.val=phaseWord k (a-1) ↔ j=crystallineCut k (a-1) := by
      change j.val=(crystallineCut k (a-1)).val ↔ j=crystallineCut k (a-1)
      exact ⟨fun h => Subtype.ext h,fun e => congrArg Subtype.val e⟩
    simpa only [crystal_phase_entry,phaseWord_origin,true_and,eq,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] using e
  have all (a : Fin 3) : v (crystallineCut k a)=v (crystallineCut k 0) := by
    fin_cases a
    · rfl
    · exact (step 1).symm
    · exact step 0
  refine ⟨v (crystallineCut k 0),fun i => ?_⟩
  by_cases hc : i.val=phaseWord k (i.val 0)
  · rw [if_pos hc]
    exact (congrArg v (show i=crystallineCut k (i.val 0) from Subtype.ext hc)).trans (all _)
  · have e := congrFun h i
    change (∑ j : BalancedCut k,crystalTransfer (3*k) 0 i.val j.val*v j)=_ at e
    simpa [crystal_phase_entry,hc] using e.symm

/-- A positive continuous real eigenvalue branch of the balanced
transfer issuing from the crystalline value one consists of Perron roots.
The sign and dominance follow from the physical transfer itself. -/
theorem balanced_physical_branch (k : ℕ) [NeZero (3*k)] (hk : 0<k) {R : ℝ} (hR : 0<R) (h1 : R≤1)
    (q : Icc 0 R → ℝ) (hq : Continuous q) (qp : ∀ s,0<q s) (q0 : q ⟨0,le_rfl,hR.le⟩=1)
    (spectrum_branch : ∀ s : Icc 0 R,0<s.val → (q s:ℂ)∈spectrum ℂ
      ((crystalPopulation (3*k) (fun _ => k) s.val).map Complex.ofReal)) :
    ∀ s : Icc 0 R,0<s.val → ∃ v : BalancedCut k → ℝ,(∀ i,0<v i) ∧
      crystalPopulation (3*k) (fun _ => k) s.val *ᵥ v=q s • v := by
  classical
  letI : Nonempty (BalancedCut k) := ⟨crystallineCut k 0⟩
  let I := Icc (0:ℝ) R
  let J := Ioc (0:ℝ) R
  let t : I := ⟨0,le_rfl,hR.le⟩
  let f (s : J) : I := ⟨s.val,s.property.1.le,s.property.2⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  let A (s : I) := crystalPopulation (3*k) (fun _ => k) s.val
  have ac (i j : BalancedCut k) : Continuous (fun s => A s i j) :=
    (continuous_crystalTransfer _ i.val j.val).comp continuous_subtype_val
  have nn (s : I) (i j : BalancedCut k) : 0≤A s i j :=
    (mul_nonneg (pow_nonneg s.property.1 _) (Nat.cast_nonneg _)).trans
      (crystal_bounds s.property.1 (s.property.2.trans h1) _ i.val j.val).1
  let C (i : BalancedCut k) := i.val=phaseWord k (i.val 0)
  have initial (v : Perron.UnitWave (BalancedCut k)) (e : A t *ᵥ v.val=q t • v.val) : ¬Perron.Mixed C v := by
    rw [show q t=1 from q0,one_smul] at e
    obtain ⟨c,h⟩ := cut_fixed k v.val e
    intro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have p (u : {i : BalancedCut k // C i}) : v.val u.val=c :=
      (h u.val).trans (if_pos u.property)
    have cc : c=0 := le_antisymm ((p i) ▸ hi) ((p j) ▸ hj)
    have zero : v.val=0 := funext fun i => by rw [h i,cc,ite_self]; rfl
    have norm := mem_sphere_zero_iff_norm.mp v.property
    simp [zero] at norm
  have small (i : BalancedCut k) (hi : ¬C i) : (∑ j,A t i j)<q t := by
    change (∑ j : BalancedCut k,crystalTransfer _ 0 i.val j.val)<_
    simp [crystal_phase_entry,show i.val≠phaseWord k (i.val 0) from hi,show q t=1 from q0]
  have near := Perron.crystal_neighbourhood A q ac hq t C initial small
  let path (n : ℕ) : J := ⟨R/((n:ℝ)+1),div_pos hR (by positivity),
    div_le_self hR.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  have pathlim : Tendsto (fun n => f (path n)) atTop (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    simpa [path,f,t,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul R
  have ev (s : J) := real_unit_eigen (A (f s)) (q (f s)) (spectrum_branch (f s) s.property.1)
  obtain ⟨n,hn⟩ := (pathlim.eventually near).exists
  have base := hn (nn _) (ev _)
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have H := Perron.positive_branch (A ∘ f) (q ∘ f) (fun i j => (ac i j).comp cf) (hq.comp cf)
    (fun j => qp _) (fun j => by
      obtain ⟨p,_,hp⟩ := crystal_population_primitive (3*k) (fun _ => k) (fun _ => hk) j.property.1 (j.property.2.trans h1)
      exact ⟨p,hp⟩) ev ⟨path n,base⟩
  intro s hs
  obtain ⟨v,he,hp⟩ := H ⟨s.val,hs,s.property.2⟩
  exact ⟨v.val,hp,he⟩

end Baxter.XYZ.Honeycomb

