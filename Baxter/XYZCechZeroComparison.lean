/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechOrdinary
import Baxter.XYZCechAmbientBoxes
import Baxter.XYZCechPhysicalOrigin
import Baxter.XYZKagomeCechRows

noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

private theorem zero_harmonic (d k : LaurentIndex n) :
    harmonicAt (axesAt d k) 0 ↔ k ∈ closedBox d := by
  rw [axesAt,harmonicAt_ofFn]
  constructor
  · rintro ⟨h,hq⟩ i
    have hb : (if (Axis.mk (d i) (k i)).missing then (1:ℤ) else 0) = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        split <;> norm_num)).mp hq.symm i (Finset.mem_univ i)
    rcases h i with ho | hm
    · exact ho
    · simp [hm] at hb
  · intro h
    refine ⟨fun i => Or.inl (h i),?_⟩
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hm : ¬(Axis.mk (d i) (k i)).missing := fun hm => (not_le.mpr hm.1) (h i).1
    simp [hm]

private theorem reads_zero (as : List Axis) (h : ∀ a ∈ as, a.overlaps) :
    readsBox as (List.replicate as.length (some false)) := by
  induction as with
  | nil => trivial
  | cons a as ih =>
    rw [List.length_cons,List.replicate_succ]
    exact ⟨Or.inl ⟨rfl,h _ (List.mem_cons_self ..)⟩,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

def zeroSample (d : LaurentIndex n) := sample d (List.replicate n (some false))

theorem zeroSample_extract (d : LaurentIndex n) (v : laurentCycles d 0) (k : LaurentIndex n) :
    zeroSample d v.val k = columnExtraction d v.val k := by
  by_cases hk : k ∈ closedBox d
  · have h : ∀ a ∈ axesAt d k, a.overlaps := by
      simpa [axesAt,Axis.overlaps,closedBox] using hk
    have hc := reads_zero _ h
    simp only [axesAt,List.length_ofFn] at hc
    exact (extract_on_cell _ _ hc (v.val k)).symm
  · have hz : (monomialCube (axesAt d k)).D (v.val k) = 0 :=
      congrArg (fun f : (laurentColumn d).space => f k) v.property.2
    obtain ⟨b,hb,he⟩ := cube_boundary_off_harmonic _ 0 (v.val k) (v.property.1 k) hz
      (fun h => hk ((zero_harmonic d k).mp h))
    have : b = 0 := by simpa [cubeGrade_bounds _ (-1) (Or.inl (by norm_num))] using hb
    have hzero : v.val k = 0 := by simpa [this] using he.symm
    change chartCoefficient _ _ (v.val k) = (cubeContraction _).extract (v.val k)
    simp [hzero]

theorem zeroSample_support (d : LaurentIndex n) (v : laurentCycles d 0) :
    zeroSample d v.val ∈ Supported (closedBox d) := by
  apply (Finsupp.mem_supported' ℂ _).mpr
  intro k hk
  rw [zeroSample_extract]
  exact (ordinaryProjection d 0 v).property k (fun h => hk ((zero_harmonic _ _).mp h))

def zeroSections (d : LaurentIndex n) : laurentCycles d 0 →ₗ[ℂ] Supported (closedBox d) :=
  ((zeroSample d).domRestrict (laurentCycles d 0)).codRestrict _ (zeroSample_support d)

/-- The zero-degree ordinary cohomology is exactly the space of homogeneous
polynomial sections, with each section read on the finite affine charts. -/
def zeroSections_equiv (d : LaurentIndex n) : laurentCycles d 0 ≃ₗ[ℂ] Supported (closedBox d) := by
  apply LinearEquiv.ofBijective (zeroSections d)
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro v hv
    change zeroSections d v = 0 at hv
    have hpr : ordinaryProjection d 0 v = 0 := by
      apply Subtype.ext
      ext k
      have H := congrArg (fun f : Supported (closedBox d) => f.val k) hv
      exact (zeroSample_extract d v k).symm.trans H
    obtain ⟨b,hb,he⟩ := (ordinary_kernel d 0 v).mp hpr
    have hb₀ : b=0 := by
      ext k
      have H := hb k
      simpa [cubeGrade_bounds _ (-1) (Or.inl (by norm_num))] using H
    apply Subtype.ext
    simpa [hb₀] using he.symm
  · intro f
    let t : boxCoefficients d 0 := ⟨f.val.toDFinsupp,fun k hk =>
      (Finsupp.mem_supported' ℂ _).mp f.property k (fun h => hk ((zero_harmonic d k).mpr h))⟩
    obtain ⟨v,hv⟩ := ordinary_onto d 0 t
    refine ⟨v,Subtype.ext ?_⟩
    ext k
    exact (zeroSample_extract d v k).trans (congrArg (fun h : boxCoefficients d 0 => h.val k) hv)

end Baxter.XYZ.Cech
