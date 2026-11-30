/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNonzeroCrystal
import Baxter.XYZColourRootContinuity
import Baxter.XYZColourRootProduct

/-! Persistence of the distinguished balanced coefficient on the physical
root branch. The roots enter only by their circle phases, which are defined
at the crystal and have no zeros. -/
noncomputable section
open Filter
open scoped Topology
namespace Baxter.XYZ.Honeycomb.Bethe
variable {P : Type*} [TopologicalSpace P]

private theorem sweep_cont (r : P → ℂ) (hr : Continuous r)
    (X : ℕ → P → ℂ) (hx : ∀ k,Continuous (X k)) {d : ℕ} (k : ℕ) (a : Fin (d+2))
    (cs : List (Fin (d+2))) (F : Fin (d+2) → List (Fin (d+2)) → P → ℂ) (hf : ∀ a cs,Continuous (F a cs)) :
    Continuous (fun p => normSweep (r p) (fun j => X j p) k a cs (fun b ds => F b ds p)) := by
  induction cs generalizing k a F with
  | nil => exact hf _ _
  | cons c cs ih =>
    simp only [normSweep]
    apply Continuous.add
    · apply Continuous.mul
      · unfold normStraight
        split_ifs <;> fun_prop
      · exact ih _ _ _ (fun _ _ => hf _ _)
    · apply Continuous.mul
      · unfold normExchange
        split_ifs <;> fun_prop
      · exact ih _ _ _ (fun _ _ => hf _ _)

private theorem inner_cont (r : P → ℂ) (hr : Continuous r)
    (tags : ℕ → P → ℂ) (ht : ∀ k,Continuous (tags k)) (nz : ∀ k p,tags k p≠0)
    (ys : List (P → ℂ)) (hy : ∀ y∈ys,Continuous y) (cs : List (Fin 2)) :
    Continuous (fun p => normInner (r p) (fun k => tags k p) (ys.map (fun y => y p)) cs) := by
  induction ys generalizing cs with
  | nil => exact continuous_const
  | cons y ys ih =>
    have cy := hy y List.mem_cons_self
    apply sweep_cont r hr (fun k p => y p/tags k p) (fun k => cy.div (ht k) (nz k))
    intro b ds
    by_cases he : b=1
    · simpa only [if_pos he] using ih (fun v hv => hy v (List.mem_cons_of_mem _ hv)) ds
    · simp only [if_neg he]; exact continuous_const

private theorem outer_cont (r : P → ℂ) (hr : Continuous r) (F : List (Fin 2) → P → ℂ)
    (hf : ∀ bs,Continuous (F bs)) (xs : List (P → ℂ)) (hx : ∀ x∈xs,Continuous x)
    (bs : List (Fin 2)) (cs : List (Fin 3)) :
    Continuous (fun p => normOuter (r p) (fun v => F v p) (xs.map (fun x => x p)) bs cs) := by
  induction xs generalizing bs cs with
  | nil => exact (hf _).mul continuous_const
  | cons x xs ih =>
    apply sweep_cont r hr (fun _ => x) (fun _ => hx _ List.mem_cons_self)
    intro b ds
    refine Fin.cases ?_ (fun j => ?_) b
    · exact continuous_const
    · exact ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)) _ _

theorem normNested_continuous (r : P → ℂ) (hr : Continuous r) {k l : ℕ}
    (X : Fin k → P → ℂ) (Y : Fin l → P → ℂ)
    (hx : ∀ i,Continuous (X i)) (hy : ∀ j,Continuous (Y j)) (nz : ∀ i p,X i p≠0)
    (cs : List (Fin 3)) : Continuous (fun p =>
      normNested (r p) (List.ofFn (fun i => X i p)) (List.ofFn (fun j => Y j p)) cs) := by
  let xs := List.ofFn X
  let ys := List.ofFn Y
  have hxs (x) (h : x∈xs) : Continuous x ∧ ∀ p,x p≠0 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨hx i,nz i⟩
  have hys (y) (h : y∈ys) : Continuous y := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact hy j
  let tags (k : ℕ) (p : P) := ((xs.map (fun x => x p)).reverse[k]?).getD 1
  have tag (j : ℕ) : Continuous (tags j) ∧ ∀ p,tags j p≠0 := by
    by_cases h : j<xs.reverse.length
    · have eq : tags j=(xs.reverse[j]) := by
        funext p
        simp [tags,←List.map_reverse,List.getElem?_map,List.getElem?_eq_getElem h]
      rw [eq]
      exact hxs _ (List.mem_reverse.mp (List.getElem_mem h))
    · have eq : tags j=fun _ => 1 := by
        funext p
        simp [tags,←List.map_reverse,List.getElem?_map,List.getElem?_eq_none (by omega : xs.reverse.length≤j)]
      rw [eq]
      exact ⟨continuous_const,fun _ => one_ne_zero⟩
  have H := outer_cont r hr (fun ds p => normInner (r p) (fun j => tags j p) (ys.map (fun y => y p)) ds)
    (fun ds => inner_cont r hr tags (fun j => (tag j).1) (fun j => (tag j).2) ys hys ds)
    xs (fun x h => (hxs x h).1) [] cs
  simpa only [xs,ys,tags,List.map_ofFn,Function.comp_def,normNested] using H

/-- For every width, the same boundary word has nonzero normalized nested
amplitude throughout a relative neighbourhood of zero on the branch. -/
theorem normNested_physical_eventually {m : ℕ} (hm : 0<m) :
    ∀ᶠ r : SmallDeformation in 𝓝 (⟨0,by norm_num⟩ : SmallDeformation),
      normNested (r.val:ℂ)
        (List.ofFn (fun i => circleValue ((crystalBranch hm r.property.1 r.property.2).1 i)))
        (List.ofFn (fun j => circleValue ((crystalBranch hm r.property.1 r.property.2).2 j)))
        (crystalWord m)≠0 := by
  let W := fun r : SmallDeformation => crystalBranch hm r.property.1 r.property.2
  let X (i : Fin (2*m)) (r : SmallDeformation) := circleValue ((W r).1 i)
  let Y (i : Fin m) (r : SmallDeformation) := circleValue ((W r).2 i)
  have c : Continuous W := crystalBranch_continuous hm
  have cc : Continuous circleValue := by unfold circleValue; fun_prop
  have cx (i) : Continuous (X i) := cc.comp ((continuous_apply i).comp c.fst)
  have cy (i) : Continuous (Y i) := cc.comp ((continuous_apply i).comp c.snd)
  have H := normNested_continuous (fun r : SmallDeformation => (r.val:ℂ))
    (Complex.continuous_ofReal.comp continuous_subtype_val) X Y cx cy
    (fun i r => Complex.exp_ne_zero _) (crystalWord m)
  apply H.continuousAt.eventually_ne
  apply normNested_crystal (K:=ℂ) m _ _ (by simp) (by simp)
  all_goals intro a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact Complex.exp_ne_zero _

theorem normNested_physical_interval {m : ℕ} (hm : 0<m) :
    ∃ ε : ℝ,0<ε ∧ ∀ r : SmallDeformation,r.val<ε →
      normNested (r.val:ℂ)
        (List.ofFn (fun i => circleValue ((crystalBranch hm r.property.1 r.property.2).1 i)))
        (List.ofFn (fun j => circleValue ((crystalBranch hm r.property.1 r.property.2).2 j)))
        (crystalWord m)≠0 := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (normNested_physical_eventually hm)
  refine ⟨ε,hε,fun r hr => h ?_⟩
  change dist r.val 0<ε
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg r.property.1] using hr

end Baxter.XYZ.Honeycomb.Bethe
