/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechLaurent
import Baxter.XYZKagomeCechSerre
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Finset.Fin

/-! Algebraic Serre duality for the complete Laurent Čech column. Only
a finite box of Laurent exponents contributes to cohomology, even though
the affine cochain spaces need not be finite dimensional. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

theorem columnResidue_single_right (d k : LaurentIndex n) (v : (laurentColumn d).space)
    (w : (monomialCube ((axesAt d k).map Axis.dual)).space) :
    columnResidue d v (DFinsupp.single k w) = cubeTrace (axesAt d k) (v k) w := by
  classical
  induction v using DFinsupp.induction with
  | h0 => simp
  | ha i a v _ _ ih =>
    simp only [map_add,LinearMap.add_apply,DFinsupp.add_apply,ih,add_left_inj]
    rw [columnResidue_single d i a]
    by_cases h : i=k
    · subst i
      rw [DFinsupp.single_eq_same,DFinsupp.single_eq_same]
    · have hn : i≠k := h
      rw [DFinsupp.single_eq_of_ne hn,DFinsupp.single_eq_of_ne hn.symm,map_zero,map_zero,LinearMap.zero_apply]

def columnDualChain (d : LaurentIndex n) :
    Chain (laurentColumn d).traceFold (dualColumn d).fold.dual where
  linear := columnResidue d
  commutes x := by
    ext w
    change columnResidue d x ((dualColumn d).D w) =
      columnResidue d ((laurentColumn d).sign ((laurentColumn d).D x)) w
    rw [(laurentColumn d).anti,map_neg,LinearMap.neg_apply]
    have h := columnResidue_stokes d ((laurentColumn d).sign x) w
    rw [(laurentColumn d).invol] at h
    exact eq_neg_of_add_eq_zero_right h

private theorem active_in_box (d k : LaurentIndex n) (h : cohomological (axesAt d k)) :
    k ∈ Finset.Icc (fun i => min 0 (d i)) (fun i => max 0 (d i)) := by
  apply Finset.mem_Icc.mpr
  have axis (i) : (⟨d i,k i⟩ : Axis).overlaps ∨ (⟨d i,k i⟩ : Axis).missing :=
    h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [Axis.overlaps,Axis.missing] at axis
  constructor
  · intro i
    change min 0 (d i)≤k i
    rcases axis i with ha|ha
    · exact (min_le_left _ _).trans ha.1
    · exact (min_le_right _ _).trans ha.2.le
  · intro i
    change k i≤max 0 (d i)
    rcases axis i with ha|ha
    · exact ha.2.trans (le_max_right _ _)
    · exact ha.1.le.trans (le_max_left _ _)

theorem columnDualChain_complete (d : LaurentIndex n) : (columnDualChain d).complete := by
  classical
  let C := laurentColumn d
  let E := dualColumn d
  let Ek := fun k => monomialCube ((axesAt d k).map Axis.dual)
  let Ck := fun k => monomialCube (axesAt d k)
  have hd_single (k) (w : (Ek k).space) : E.D (DFinsupp.single k w)=DFinsupp.single k ((Ek k).D w) :=
    DFinsupp.mapRange_single (hf:=fun j => map_zero (Ek j).D)
  apply complete_of_injective_surjective
  · intro x hx he
    change (laurentColumn d).space at x
    apply (traceFold_boundary C x).mpr
    obtain ⟨l,hl⟩ := he
    change Module.Dual ℂ E.space at l
    have hC := (traceFold_cycle C x).mp hx
    change x ∈ (DFinsupp.mapRange.linearMap (fun k => (Ck k).D)).range
    rw [DFinsupp.range_mapRangeLinearMap]
    intro k _
    apply (cube_trace_radical (axesAt d k) (x k) (DFunLike.congr_fun hC k)).mp
    intro w hw
    have h := DFunLike.congr_fun hl (DFinsupp.single k w)
    change columnResidue d x (DFinsupp.single k w) = l (E.D (DFinsupp.single k w)) at h
    rw [columnResidue_single_right,hd_single] at h
    change (Ek k).D w=0 at hw
    rw [hw,DFinsupp.single_zero,map_zero] at h
    exact h
  · intro l hl
    change Module.Dual ℂ E.space at l
    have hE (w : E.space) : l (E.D w)=0 := DFunLike.congr_fun hl w
    let lk (k) : Module.Dual ℂ (Ek k).space := l.comp (DFinsupp.lsingle (R:=ℂ) (M:=fun k => (Ek k).space) k)
    have local_closed (k) : (Ek k).fold.dual.d (lk k)=0 := by
      ext w
      change (Ek k).space at w
      have h := hE (DFinsupp.single k w)
      rw [hd_single] at h
      exact h
    choose a b ha hb using fun k =>
      cubeDualChain_complete (axesAt d k) 0 (lk k) (map_zero _) (by rw [map_zero,local_closed])
    change (k : LaurentIndex n) → (Ck k).space at a
    change (k : LaurentIndex n) → Module.Dual ℂ (Ek k).space at b
    let box := Finset.Icc (fun i => min 0 (d i)) (fun i => max 0 (d i))
    let x : C.space := DFinsupp.mk box (fun k => a k.val)
    have hx : C.traceFold.d x=0 := by
      apply DFinsupp.ext
      intro k
      change (Ck k).traceFold.d (x k)=0
      by_cases hk : k∈box
      · dsimp only [x]
        rw [DFinsupp.mk_of_mem hk]
        exact ha k
      · dsimp only [x]
        rw [DFinsupp.mk_of_notMem hk]
        exact ((Ck k).traceFold.d).map_zero
    have ha' (k) (w : (Ek k).space) (hw : (Ek k).D w=0) :
        (l-columnResidue d x) (DFinsupp.single k w)=0 := by
      change lk k w-columnResidue d x (DFinsupp.single k w)=0
      rw [columnResidue_single_right]
      by_cases hk : k∈box
      · have H := DFunLike.congr_fun (hb k) w
        change cubeTrace _ (a k) w+b k ((Ek k).D w)=lk k w at H
        rw [hw,map_zero,add_zero] at H
        dsimp only [x]
        rw [DFinsupp.mk_of_mem hk,H,sub_self]
      · have noactive : ¬cohomological ((axesAt d k).map Axis.dual) := by
          intro h
          apply hk
          apply active_in_box d k
          intro α hα
          have t := h α.dual (List.mem_map_of_mem hα)
          simpa only [Axis.dual_overlaps,Axis.dual_missing,or_comm] using t
        obtain ⟨v,hv⟩ := (cube_exact_iff _ w hw).mpr (inactive_extract _ noactive w)
        have H := DFunLike.congr_fun (local_closed k) v
        change lk k ((Ek k).D v) = 0 at H
        dsimp only [x]
        rw [hv] at H
        rw [DFinsupp.mk_of_notMem hk,map_zero,LinearMap.zero_apply,H,sub_self]
    have annih : l-columnResidue d x ∈ (LinearMap.ker E.D).dualAnnihilator := by
      apply ((LinearMap.ker E.D).mem_dualAnnihilator _).mpr
      intro w hw
      have H : ∑ k ∈ w.support, DFinsupp.single k (w k) = w := DFinsupp.sum_single
      rw [←H,map_sum]
      exact Finset.sum_eq_zero (fun k _ => ha' k _ (DFunLike.congr_fun hw k))
    rw [←LinearMap.range_dualMap_eq_dualAnnihilator_ker] at annih
    obtain ⟨b,hb⟩ := annih
    refine ⟨x,b,hx,?_⟩
    change columnResidue d x + E.D.dualMap b=l
    rw [hb]
    abel

end Baxter.XYZ.Cech
