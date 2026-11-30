/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechLaurent

/-! Coefficientwise reconstruction of a full product-cover cochain from
the Laurent polynomials on the affine chart intersections. -/
noncomputable section
open scoped Classical
namespace Baxter.XYZ.Cech

def cellAllowed : List Axis → List (Option Bool) → Prop
  | [],[] => True
  | a::as,some false::c => 0≤a.exponent ∧ cellAllowed as c
  | a::as,some true::c => a.exponent≤a.twist ∧ cellAllowed as c
  | _::as,none::c => cellAllowed as c
  | _,_ => False

private def assembleCube : (as : List Axis) → (List (Option Bool) → ℂ) → (monomialCube as).space
  | [],f => f []
  | a::as,f => ⟨(if a.exponent<0 then 0 else assembleCube as (fun c => f (some false::c)),
      if a.twist<a.exponent then 0 else assembleCube as (fun c => f (some true::c)),
      assembleCube as (fun c => f (none::c))),
      fun h => if_pos h, fun h => if_pos h⟩

private theorem assembleCube_read (as : List Axis) (f : List (Option Bool) → ℂ) (c : List (Option Bool))
    (hc : c.length=as.length) :
    chartCoefficient as c (assembleCube as f) = if cellAllowed as c then f c else 0 := by
  classical
  induction as generalizing c f with
  | nil =>
    have : c=[] := List.length_eq_zero_iff.mp hc
    subst c
    rw [if_pos (show cellAllowed [] [] from trivial)]
    rfl
  | cons a as ih =>
    cases c with
    | nil => simp at hc
    | cons b c =>
      have hl : c.length=as.length := Nat.succ.inj hc
      cases b with
      | none => exact ih _ _ hl
      | some b =>
        cases b with
        | false =>
          change chartCoefficient as c (if a.exponent<0 then 0 else _) = _
          by_cases ha : a.exponent<0
          · simp [ha,cellAllowed,not_le.mpr ha]
          · simp only [ha,if_false,cellAllowed,le_of_not_gt ha,true_and]
            exact ih _ _ hl
        | true =>
          change chartCoefficient as c (if a.twist<a.exponent then 0 else _) = _
          by_cases ha : a.twist<a.exponent
          · simp [ha,cellAllowed,not_le.mpr ha]
          · simp only [ha,if_false,cellAllowed,le_of_not_gt ha,true_and]
            exact ih _ _ hl

theorem chartCoefficient_supported (as : List Axis) (c : List (Option Bool)) (v : (monomialCube as).space)
    (hc : c.length=as.length) (h : ¬cellAllowed as c) : chartCoefficient as c v=0 := by
  induction as generalizing c with
  | nil =>
    have : c=[] := List.length_eq_zero_iff.mp hc
    subst c
    exact (h trivial).elim
  | cons a as ih =>
    cases c with
    | nil => simp at hc
    | cons b c =>
      have hl : c.length=as.length := Nat.succ.inj hc
      cases b with
      | none => exact ih c v.val.2.2 hl h
      | some b =>
        cases b with
        | false =>
          change chartCoefficient as c v.val.1=0
          by_cases ha : a.exponent<0
          · rw [v.property.1 ha,map_zero]
          · exact ih c v.val.1 hl (fun h' => h ⟨le_of_not_gt ha,h'⟩)
        | true =>
          change chartCoefficient as c v.val.2.1=0
          by_cases ha : a.twist<a.exponent
          · rw [v.property.2 ha,map_zero]
          · exact ih c v.val.2.1 hl (fun h' => h ⟨le_of_not_gt ha,h'⟩)

private def cellAddresses : ℕ → Finset (List (Option Bool))
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion (fun b : Option Bool => (cellAddresses n).image (b::·))

private theorem memCellAddresses (c : List (Option Bool)) : c∈cellAddresses c.length := by
  induction c with
  | nil => simp [cellAddresses]
  | cons b c ih =>
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ b,Finset.mem_image.mpr ⟨c,ih,rfl⟩⟩

variable {n : ℕ}

def cellLaurent (d : LaurentIndex n) (c : List (Option Bool)) : Submodule ℂ (Laurent (Fin n)) where
  carrier := {v | ∀ k, ¬cellAllowed (axesAt d k) c → v k=0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb k hk; simp [ha k hk,hb k hk]
  smul_mem' := by intro r a ha k hk; simp [ha k hk]

theorem sample_cellLaurent (d : LaurentIndex n) (v : (laurentColumn d).space)
    (c : List (Option Bool)) (hc : c.length=n) : sample d c v∈cellLaurent d c := by
  intro k hk
  exact chartCoefficient_supported _ c (v k) (by simpa [axesAt] using hc) hk

/-- The local Laurent polynomials may be chosen independently on every cell.
Their coordinates assemble into a cochain with finite Laurent support. -/
theorem sample_onto_cells (d : LaurentIndex n) (f : List (Option Bool) → Laurent (Fin n))
    (hf : ∀ c,c.length=n → f c∈cellLaurent d c) :
    ∃ v : (laurentColumn d).space, ∀ c,c.length=n → sample d c v=f c := by
  classical
  let K := (cellAddresses n).biUnion (fun c => (f c).support)
  let v : (laurentColumn d).space := DFinsupp.mk K (fun k =>
    assembleCube (axesAt d k.val) (fun c => f c k.val))
  refine ⟨v,fun c hc => ?_⟩
  ext k
  change chartCoefficient (axesAt d k) c (v k)=f c k
  dsimp only [v]
  by_cases hk : k∈K
  · rw [DFinsupp.mk_of_mem hk,assembleCube_read _ _ _ (by simpa [axesAt] using hc)]
    split_ifs with h
    · rfl
    · exact (hf c hc k h).symm
  · rw [DFinsupp.mk_of_notMem hk,map_zero]
    apply Eq.symm
    apply Finsupp.notMem_support_iff.mp
    exact fun h => hk (Finset.mem_biUnion.mpr ⟨c,hc ▸ memCellAddresses c,h⟩)

end Baxter.XYZ.Cech
