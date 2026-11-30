/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechUpperNormal

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

omit [NeZero x] [NeZero y] in
private theorem residual_off (v : (topExterior e index z).family) (hv : v ∈ pivotResidual e index z)
    (S : Finset (Fin k)) (h : ¬∃ t, doubleAt index S (0,t)) : v S=0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  rw [Pi.add_apply,((mem_fixedDouble ..).mp ha S).2 (fun H => h ⟨false,H⟩),
    ((mem_fixedDouble ..).mp hb S).2 (fun H => h ⟨true,H⟩),add_zero]

private theorem residual_on (hx : 2 ≤ x) (hy : 2 ≤ y) (v : (topExterior e index z).family)
    (hv : v ∈ pivotResidual e index z) (S : Finset (Fin k)) (t : Bool) (hs : doubleAt index S (0,t)) :
    v S ∈ topPivots (numberedFace e (0,t)) (spinTwist e index S) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  have hne : ¬doubleAt index S (0,!t) := fun h => by
    have he := congrArg Prod.snd (doubleAt_unique index hx hy S _ _ hs h)
    cases t <;> contradiction
  cases t
  · rw [Pi.add_apply,((mem_fixedDouble ..).mp hb S).2 hne,add_zero]
    exact ((mem_fixedDouble ..).mp ha S).1
  · rw [Pi.add_apply,((mem_fixedDouble ..).mp ha S).2 hne,zero_add]
    exact ((mem_fixedDouble ..).mp hb S).1

omit [NeZero x] [NeZero y] in
theorem single_side_twist (U : Finset (Fin k)) (t : Bool)
    (hu : ∀ v, (vertexOccupation index U v).val = singleSide t v) :
    spinTwist e index U = spinDegree (fun _ => false) := by
  funext i
  rw [twist_subset]
  cases t <;> simp [edgeLoad,sideOccupation,hu,singleSide,spinDegree]

theorem residual_detects (hx : 2 ≤ x) (hy : 2 ≤ y) (v : (topExterior e index z).family)
    (hv : v ∈ pivotResidual e index z) (hz : (topExterior e index z).boundary v = 0) :
    v=0 := by
  classical
  let K := topExterior e index z
  funext S
  by_cases h : ∃ t, doubleAt index S (0,t)
  · obtain ⟨t,hd⟩ := h
    let d : Cell x y × Bool := (0,t)
    have hrow (p : Bool) :
        let i := index.symm (d,p)
        let U := S.erase i
        K.row U i (by simp [U]) (v (insert i U)) = 0 := by
      dsimp only
      let i := index.symm (d,p)
      let U := S.erase i
      have hn : i∉U := by simp [U]
      have hh := congrFun hz U
      change K.boundary v U=0 at hh
      rw [K.boundary_apply,Finset.sum_eq_single i] at hh
      · simpa only [SubsetRows.summand,dif_neg hn,LinearMap.smul_apply,LinearMap.comp_apply,
          LinearMap.proj_apply,smul_eq_zero,sign_inv,false_or] using hh
      · intro j _ hji
        by_cases hj : j∈U
        · simp [SubsetRows.summand,hj]
        · have eT : v (insert j U)=0 := residual_off e index z v hv _ (fun h' =>
            hji (only_centre_preimage index hx hy U t (removal_single_side index S d hd p)
              i j hn hj (by simp [i,d]) h').symm)
          simp [SubsetRows.summand,hj,eT]
      · simp
    let m := spinTwist e index S
    let d' : LaurentIndex n := spinDegree (fun _ => false)
    have widths (p : Bool) : d' = addPowers m (rowWidth e d) := by
      let i := index.symm (d,p)
      let U := S.erase i
      have hi : i∈S := double_contains index S d hd p
      have H := spinTwist_insert e index U i (by simp [U])
      rw [show insert i U=S from Finset.insert_erase hi] at H
      have hu := single_side_twist e index U t (removal_single_side index S d hd p)
      simpa [hu,i,m,d'] using H
    apply top_rows_detect e d z (fun _ => false) (fun _ => rfl) m d' (widths false) rfl (v S)
      (residual_on e index z hx hy v hv S t hd)
    intro p
    let i := index.symm (d,p)
    let U := S.erase i
    have hi : i∈S := double_contains index S d hd p
    let hw := spinTwist_insert e index U i (by simp [U])
    have H : topRowBetween e z (index i).1 (index i).2 _ _ hw (v (insert i U))=0 := hrow p
    choose a ha using fun T => Submodule.Quotient.mk_surjective _ (v T)
    have hu := single_side_twist e index U t (removal_single_side index S d hd p)
    rw [←ha,topRowBetween_mk] at H ⊢
    have hcast : spinTwist e index U = d' := hu
    rw [hcast] at H
    simpa only [show insert i U=S from Finset.insert_erase hi,i,Equiv.apply_symm_apply] using H
  · exact residual_off e index z v hv S h

theorem upper_row_exact (hx : 2 ≤ x) (hy : 2 ≤ y)
    (v : (topExterior e index z).family) (hg : ∀ S,S.card≠n+1 → v S=0)
    (hz : (topExterior e index z).boundary v=0) :
    v ∈ LinearMap.range (topExterior e index z).boundary := by
  let K := topExterior e index z
  obtain ⟨_,⟨a,rfl⟩,r,hr,he⟩ := Submodule.mem_sup.mp (upper_normal_form e index z hx hy v hg)
  have hzero : K.boundary r = 0 := by
    rw [←he,map_add,K.boundary_square,zero_add] at hz
    exact hz
  have hr' := residual_detects e index z hx hy r hr hzero
  exact ⟨a,by simpa [hr'] using he⟩

end Baxter.XYZ.Cech
