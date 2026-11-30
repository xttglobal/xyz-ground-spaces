/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRawCellExact
import Baxter.XYZKagomeRawSquareOperators
import Baxter.XYZKagomeCubicalInduction

/-! The regular Laurent subspaces over the cubical face poset, with
the physical differential, grading signs and two-open excision. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

def rawSupport (t : Fin n → Option Bool) : Submodule ℂ (RawArray n k) where
  carrier := {a | rawAllowed e index t a}
  zero_mem' := fun _ => (cellLaurent _ _).zero_mem
  add_mem' := fun h g s => (cellLaurent _ _).add_mem (h s) (g s)
  smul_mem' := fun r _ h s => (cellLaurent _ _).smul_mem r (h s)

def squareSupport (c : Fin n → Option Bool) : Submodule ℂ (RawSquare n k) :=
  (rawSupport e index c).prod ((rawSupport e index (principalCell false c)).prod
    ((rawSupport e index (principalCell true c)).prod (rawSupport e index (fun _ => none))))

theorem rawSupport_le {c t : Fin n → Option Bool} (h : Refines c t) : rawSupport e index c≤rawSupport e index t := by
  intro a ha s j hj
  apply ha s j
  intro hc
  apply hj
  apply (cellWeight_support _ _ _).mpr
  have H := (cellWeight_support _ _ _).mp hc
  intro i
  constructor
  · intro ht
    simpa [cellWeight,ht,h i false ht] using (H i).1 (h i false ht)
  · intro ht
    simpa [cellWeight,ht,h i true ht] using (H i).2 (h i true ht)

private theorem principal_mono {c t : Fin n → Option Bool} (h : Refines c t) (b : Bool) :
    Refines (principalCell b c) (principalCell b t) := by
  intro i a ha
  unfold principalCell at ha ⊢
  by_cases ht : t i=some (!b)
  · simp [ht] at ha
  · rw [if_neg ht] at ha
    rw [h i a ha]
    have ne : a≠ !b := by simpa [ha] using ht
    simp [ne]

theorem squareSupport_le {c t : Fin n → Option Bool} (h : Refines c t) :
    squareSupport e index c≤squareSupport e index t := fun _ H =>
  ⟨rawSupport_le e index h H.1,rawSupport_le e index (principal_mono h false) H.2.1,
    rawSupport_le e index (principal_mono h true) H.2.2.1,H.2.2.2⟩

theorem rawD_regular (z : ℂ) (b : Fin n → Option Bool) {a : RawArray n k} (h : a∈rawSupport e index b) :
    rawD e index z a∈rawSupport e index b := by
  have refl : Refines b b := fun _ _ h => h
  obtain ⟨u,rfl⟩ := (restoreArray_iff e index refl a).mp h
  exact (restoreArray_iff e index refl _).mpr ⟨_,restore_arrayD e index z refl u⟩

private theorem rawParity_regular (b : Fin n → Option Bool) {a : RawArray n k} (h : a∈rawSupport e index b) :
    rawParity a∈rawSupport e index b := fun s => (cellLaurent _ _).smul_mem _ (h s)

theorem squareSupport_stable (z : ℂ) (b : Fin n → Option Bool) (v : RawSquare n k)
    (h : v∈squareSupport e index b) :
    squareLinear e index z v∈squareSupport e index b ∧ squareSign v∈squareSupport e index b := by
  let t : Fin n → Option Bool := fun _ => none
  have ht (c : Fin n → Option Bool) : Refines c t := fun i a H => by simp [t] at H
  refine ⟨⟨rawD_regular e index z _ h.1,?_,?_,?_⟩,⟨rawParity_regular _ _ _ h.1,
    (rawSupport _ _ _).neg_mem (rawParity_regular e index _ h.2.1),
    (rawSupport _ _ _).neg_mem (rawParity_regular e index _ h.2.2.1),rawParity_regular _ _ _ h.2.2.2⟩⟩
  · exact (rawSupport e index _).sub_mem (rawSupport_le e index (principal_refines false b) h.1)
      (rawD_regular e index z _ h.2.1)
  · exact (rawSupport e index _).sub_mem (rawSupport_le e index (principal_refines true b) h.1)
      (rawD_regular e index z _ h.2.2.1)
  · exact (rawSupport e index t).add_mem ((rawSupport e index t).sub_mem (rawSupport_le e index (ht _) h.2.2.1)
      (rawSupport_le e index (ht _) h.2.1)) (rawD_regular e index z t h.2.2.2)

def cellAt (c : SpinCell) (hc : c.length=n) (i : Fin n) : Option Bool := c.get (i.cast hc.symm)

theorem cellAt_list (c : SpinCell) (hc : c.length=n) : List.ofFn (cellAt c hc)=c := by
  subst n
  exact List.ofFn_get c

private theorem CubicalFacet.stays {c t : SpinCell} (h : CubicalFacet t c) (j : ℕ) (b : Bool) :
    c[j]?=some (some b) → t[j]?=some (some b) := by
  induction h generalizing j with
  | head a c => cases j <;> simp
  | tail a h ih => cases j with
    | zero => exact id
    | succ j => exact ih j

theorem CubicalFacet.refines {c t : SpinCell} (h : CubicalFacet t c) (hc : c.length=n) :
    Refines (cellAt t (h.length.trans hc)) (cellAt c hc) := by
  intro i b hb
  have H := h.stays i.val b
  have hc' : i.val<c.length := by omega
  have ht' : i.val<t.length := by rw [h.length]; exact hc'
  have h₀ : c[i.val]?=some (some b) := by
    rw [List.getElem?_eq_getElem hc']
    exact congrArg some hb
  have h₁ := H h₀
  rw [List.getElem?_eq_getElem ht'] at h₁
  exact Option.some.inj h₁

variable [NeZero x] [NeZero y]

theorem physical_square_primitive (z : ℂ) (hz : z^2≠1) (v : SpinCell → RawSquare n k)
    (reg : ∀ c,squareAllowed e index c (v (List.ofFn c)))
    (hd : ∀ c,squareD e index z (v c)=0) (hc : ∀ c,cellBoundary v c=0) :
    ∃ w : SpinCell → RawSquare n k,(∀ c,squareAllowed e index c (w (List.ofFn c))) ∧
      ∀ c,c.length=n → cubicalTotal (squareLinear e index z) squareSign w c=v c := by
  classical
  let K (c : SpinCell) := if h : c.length=n then squareSupport e index (cellAt c h) else ⊥
  have HK {c} (h : c.length=n) : K c=squareSupport e index (cellAt c h) := dif_pos h
  obtain ⟨w,hw,H⟩ := cubical_regular_primitive n (squareLinear e index z) squareSign (squareLinear_square e index z)
    (squareLinear_anti e index z) K (fun h hlen => by rw [HK hlen,HK (h.length.trans hlen)]; exact squareSupport_le _ _ (h.refines hlen))
    (fun c h => by rw [HK h]; exact squareSupport_stable _ _ z _)
    (fun c h => by rw [HK h]; exact raw_cell_exact _ _ z hz _)
    v (fun c h => by
      rw [HK h]
      change squareAllowed e index (cellAt c h) (v c)
      have H := reg (cellAt c h)
      rwa [cellAt_list] at H)
    (fun c _ => by change squareD _ _ _ _+squareSign (cellBoundary v c)=0; rw [hd,hc,map_zero,add_zero])
  refine ⟨w,fun c => ?_,H⟩
  have h := hw (List.ofFn c) List.length_ofFn
  rw [HK List.length_ofFn] at h
  have eq : cellAt (List.ofFn c) List.length_ofFn=c := by funext i; simp [cellAt]
  rw [eq] at h
  exact h

end Baxter.XYZ.Cech
