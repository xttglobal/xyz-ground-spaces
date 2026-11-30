/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNonzeroBranch
import Baxter.XYZColourBetheNonzeroBoundary
import Baxter.XYZColourBetheGaugeBridge
import Baxter.XYZColourBetheShuffle
import Baxter.XYZColourRapidities

/-! A nonzero balanced boundary component of the physical nested Bethe vector
throughout a positive interval at every balanced strip width. The statement
allows arbitrary choices of the sixth roots in principal gradation. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

/-- A single boundary word works for every sufficiently small positive
deformation and every lift of the ordered physical root phases. -/
theorem physical_nested_coefficient {m : ℕ} (hm : 0<m) :
    ∃ ε : ℝ,0<ε ∧ ∀ (r : SmallDeformation),0<r.val → r.val<ε →
      ∀ (s : ℂ),s^3=(r.val:ℂ) → ∀ (v : Fin (2*m) → ℂ) (u : Fin m → ℂ),
      (∀ i,v i^6=s^3*circleValue ((crystalBranch hm r.property.1 r.property.2).1 i)) →
      (∀ j,u j^6=(s^3)^2*circleValue ((crystalBranch hm r.property.1 r.property.2).2 j)) →
      taggedTensor s (3*m) (List.ofFn v) (nestedWave s (List.ofFn v) (List.ofFn u)) (crystalWord m)≠0 := by
  obtain ⟨ε,hε,ok⟩ := normNested_physical_interval hm
  refine ⟨ε,hε,?_⟩
  intro r hr hεr s hs v u hv hu
  have hn : s≠0 := by
    intro h
    have h0 : (r.val:ℂ)≠0 := by exact_mod_cast hr.ne'
    exact h0 (by simpa [h] using hs.symm)
  let w := crystalBranch hm r.property.1 r.property.2
  have hvs : (List.ofFn v).map (fun z => z^6) =
      (List.ofFn w.1).map (fun t => s^3*circleValue t) := by
    simp only [List.map_ofFn]
    exact congrArg List.ofFn (funext hv)
  have hus : (List.ofFn u).map (fun z => z^6) =
      (List.ofFn w.2).map (fun t => (s^3)^2*circleValue t) := by
    simp only [List.map_ofFn]
    exact congrArg List.ofFn (funext hu)
  rw [tagged_tensorWord]
  apply (physical_nested_gauge_ne_zero_iff (s:=s) (vs:=List.ofFn v) (ws:=List.ofFn u)
    (θ:=List.ofFn w.1) (φ:=List.ofFn w.2) (cs:=crystalWord m) (n:=3*m)
    hn hvs hus (length_crystalWord m)).mpr
  simpa only [w,hs,List.map_ofFn,Function.comp_def] using ok r hεr

/-- The positive-interval witness for the ordered physical rapidity lists.
The cut is the balanced word whose colour at the origin is zero. -/
theorem physical_betheWave_interval {m : ℕ} (hm : 0<m) [NeZero (3*m)] :
    ∃ ε : ℝ,0<ε ∧ ∀ r : SmallDeformation,0<r.val → r.val<ε →
      ∀ s : ℂ,s^3=(r.val:ℂ) →
      let w := crystalBranch hm r.property.1 r.property.2
      readWave (taggedTensor s (3*m) (outerRapidities r.val w)
        (nestedWave s (outerRapidities r.val w) (innerRapidities r.val w)))
        (phaseWord m 0)≠0 := by
  obtain ⟨ε,hε,ok⟩ := physical_nested_coefficient hm
  refine ⟨ε,hε,?_⟩
  intro r hr hεr s hs
  let w := crystalBranch hm r.property.1 r.property.2
  dsimp only
  rw [readWave_phaseWord]
  apply ok r hr hεr s hs (fun i => physicalRapidity r.val (w.1 i))
    (fun j => physicalRapidity (r.val^2) (w.2 j))
  · intro i
    rw [physicalRapidity_six,hs]
  · intro j
    rw [physicalRapidity_six,hs,Complex.ofReal_pow]

end Baxter.XYZ.Honeycomb.Bethe
