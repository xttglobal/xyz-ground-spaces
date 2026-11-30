/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechOrdinary
import Baxter.XYZKagomeCechRows
import Baxter.XYZCechPhysical

noncomputable section
namespace Baxter.XYZ.Cech

variable {n x y : ℕ}

private theorem harmonic_bounds (as : List Axis) (q : ℤ) (h : harmonicAt as q) :
    0 ≤ q ∧ q ≤ as.length := by
  induction as generalizing q with
  | nil => change q = 0 at h; simp [h]
  | cons a as ih =>
    rcases h with ⟨_,hh⟩ | ⟨_,hh⟩
    · have H := ih _ hh
      simp; omega
    · have H := ih _ hh
      simp; omega

private theorem harmonic_top (as : List Axis) :
    harmonicAt as as.length ↔ ∀ a ∈ as, a.missing := by
  induction as with
  | nil => simp [harmonicAt]
  | cons a as ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,harmonicAt,add_sub_cancel_right,ih,
      List.forall_mem_cons]
    have hn : ¬harmonicAt as ((as.length:ℤ)+1) := fun h => by
      have := (harmonic_bounds _ _ h).2
      omega
    simp [hn]

private theorem box_top_iff (d k : LaurentIndex n) :
    harmonicAt (axesAt d k) n ↔ k ∈ gap d := by
  have hl : (axesAt d k).length = n := by simp [axesAt]
  have H := harmonic_top (axesAt d k)
  rw [hl] at H
  rw [H]
  simp [axesAt,gap,Axis.missing,and_comm]

private theorem reads_top (as : List Axis) (h : ∀ a ∈ as, a.missing) :
    readsBox as (List.replicate as.length none) := by
  induction as with
  | nil => trivial
  | cons a as ih =>
    rw [List.length_cons,List.replicate_succ]
    exact ⟨Or.inr ⟨rfl,h _ (List.mem_cons_self ..)⟩,ih (fun b hb => h _ (List.mem_cons_of_mem _ hb))⟩

/-- The final cubical coefficient is the all-overlap Laurent sample
at every spin exponent in the residue box. -/
theorem top_sample_coeff (d k : LaurentIndex n) (hk : k ∈ gap d)
    (v : (laurentColumn d).space) :
    columnExtraction d v k = sample d (List.replicate n none) v k := by
  have h := (box_top_iff d k).mpr hk
  have hl : (axesAt d k).length = n := by simp [axesAt]
  have hr := reads_top (axesAt d k) ((harmonic_top _).mp (by simpa [hl] using h))
  rw [hl] at hr
  exact extract_on_cell _ _ hr (v k)

/-- The quotient obtained by taking the top Laurent chart is the
top ordinary cohomology of the full cubical group. -/
def topSample (d : LaurentIndex n) : (laurentColumn d).space →ₗ[ℂ] Top d :=
  (LinearMap.range (lastBoundary d)).mkQ.comp (sample d (List.replicate n none))

theorem topSample_exact (d : LaurentIndex n) (v : laurentCycles d n) :
    topSample d v.val = 0 ↔ v.val ∈ laurentBoundaries d n := by
  rw [← ordinary_kernel]
  have hr : topSample d v.val = 0 ↔ residue d (sample d (List.replicate n none) v.val) = 0 := by
    change Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero,residue_exact]
    rfl
  rw [hr]
  constructor
  · intro h
    apply Subtype.ext
    ext k
    by_cases hk : k ∈ gap d
    · change columnExtraction d v.val k = 0
      rw [top_sample_coeff d k hk]
      have he := congrArg (fun p : Supported (gap d) => p.val k) h
      simpa [residue_apply,hk] using he
    · exact (ordinaryProjection d n v).property _ (fun h => hk ((box_top_iff d k).mp h))
  · intro h
    apply Subtype.ext
    ext k
    rw [residue_apply]
    split_ifs with hk
    · have he := congrArg (fun p : boxCoefficients d n => p.val k) h
      exact (top_sample_coeff d k hk v.val).symm.trans he
    · rfl

/-- Every Laurent residue of the top quotient has a homogeneous closed
representative in the full cubical complex. -/
theorem topSample_onto_cycles (d : LaurentIndex n) (t : Top d) :
    ∃ v : laurentCycles d n, topSample d v.val = t := by
  classical
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective _ t
  let a := residue d f
  let A : boxCoefficients d n := ⟨a.val.toDFinsupp,by
    intro k hk
    change (residue d f).val k = 0
    rw [residue_apply,if_neg (show k ∉ gap d from fun he => hk ((box_top_iff d k).mpr he))]⟩
  obtain ⟨v,hv⟩ := ordinary_onto d n A
  refine ⟨v,(topCohomology d).injective ?_⟩
  apply Subtype.ext
  ext k
  change (residue d (sample d (List.replicate n none) v.val)).val k = (residue d f).val k
  by_cases hk : k ∈ gap d
  · have h := congrArg (fun c : boxCoefficients d n => c.val k) hv
    change columnExtraction d v.val k = (residue d f).val k at h
    simpa only [residue_apply,if_pos hk,top_sample_coeff d k hk] using h
  · simp [residue_apply,hk]

theorem doubled_face_width (e : Fin n ≃ Edge x y) (u : Cell x y × Bool)
    (S : Fin n → Bool) (hS : ∀ k, S (numberedFace e u k) = false) :
    spinDegree S = addPowers (spinDegree (addFace (numberedFace e u) S)) (rowWidth e u) := by
  funext i
  have hh (k : Fin 3) : i = numberedFace e u k ↔ e i = honeycombFace u k := e.eq_symm_apply
  change spinDegree S i = spinDegree (addFace (numberedFace e u) S) i + (rowWidth e u i : ℤ)
  let hit := i=numberedFace e u 0 ∨ i=numberedFace e u 1 ∨ i=numberedFace e u 2
  have width : rowWidth e u i = if hit then 1 else 0 := by simp only [hit,rowWidth,hh]
  have mask : addFace (numberedFace e u) S i = if hit then true else S i := by
    unfold addFace insertFace hit
    split_ifs <;> tauto
  rw [width]
  simp only [spinDegree,mask]
  by_cases h : hit
  · have hi : S i=false := by
      rcases h with h|h|h
      · simpa only [h] using hS 0
      · simpa only [h] using hS 1
      · simpa only [h] using hS 2
    simp [h,hi]
  · simp [h]

/-- The map on top-degree Čech cycles induced by the two ordered
homogeneous equations is the already computed physical contraction. -/
theorem topSample_face (e : Fin n ≃ Edge x y) (u : Cell x y × Bool)
    (S : Fin n → Bool) (hS : ∀ k, S (numberedFace e u k) = false)
    (z : ℂ) (v : (laurentColumn (spinDegree (addFace (numberedFace e u) S))).space) (p : Bool) :
    faceKoszul z (numberedFace e u) S hS (topSample _ v) p =
      topSample _ ((if p then rowBetween e z u false _ _ (doubled_face_width e u S hS)
          else -rowBetween e z u true _ _ (doubled_face_width e u S hS)) v) := by
  change faceKoszul _ _ _ _ (Submodule.Quotient.mk _) _ = Submodule.Quotient.mk _
  rw [faceKoszul_mk]
  cases p <;> simp [koszulTwo]
  · exact congrArg Submodule.Quotient.mk (sample_rowBetween e z u true _ _ (doubled_face_width e u S hS) v _).symm
  · exact congrArg Submodule.Quotient.mk (sample_rowBetween e z u false _ _ (doubled_face_width e u S hS) v _).symm

/-- A doubly occupied physical trilinear face supplies a closed cubical
preimage of any pair of ordinary top target classes. -/
theorem top_single_double_onto (e : Fin n ≃ Edge x y) (u : Cell x y × Bool)
    (S : Fin n → Bool) (hS : ∀ k, S (numberedFace e u k) = false) (z : ℂ)
    (v : Bool → laurentCycles (spinDegree S) n) :
    ∃ b : laurentCycles (spinDegree (addFace (numberedFace e u) S)) n, ∀ p,
      topSample _ ((if p then rowBetween e z u false _ _ (doubled_face_width e u S hS)
          else -rowBetween e z u true _ _ (doubled_face_width e u S hS)) b.val) =
        topSample _ (v p).val := by
  obtain ⟨t,ht⟩ := faceKoszul_onto z (numberedFace e u) S hS (fun p => topSample _ (v p).val)
  obtain ⟨b,hb⟩ := topSample_onto_cycles _ t
  refine ⟨b,fun p => ?_⟩
  rw [← topSample_face,hb]
  exact congrFun ht p

/-- A common double source solves the two parity-row equations with any
prescribed top residues. The exterior signs can therefore be imposed
separately for the two order positions in a labelled subset. -/
theorem unsigned_pair_onto (e : Fin n ≃ Edge x y) (u : Cell x y × Bool)
    (S : Fin n → Bool) (hS : ∀ j, S (numberedFace e u j) = false) (z : ℂ)
    (t : Bool → Top (spinDegree S)) :
    ∃ b : laurentCycles (spinDegree (addFace (numberedFace e u) S)) n, ∀ p,
      topSample _ (rowBetween e z u p _ _ (doubled_face_width e u S hS) b.val) = t p := by
  let target (p : Bool) := if p then t false else -t true
  obtain ⟨a,ha⟩ := faceKoszul_onto z (numberedFace e u) S hS target
  obtain ⟨b,hb⟩ := topSample_onto_cycles _ a
  have he (p : Bool) := (topSample_face e u S hS z b.val p).symm.trans
    (by simpa only [hb] using congrFun ha p)
  refine ⟨b,?_⟩
  intro p
  cases p
  · exact he true
  · simpa [target] using he false

/-- The preceding comparison can be used at the exact dependent source
and target twists of exterior subsets. The common target identifies the
source twist by cancellation at each physical spin. -/
theorem high_pair_preimage (e : Fin n ≃ Edge x y) (u : Cell x y × Bool) (z : ℂ)
    (d d' : LaurentIndex n) (width : d' = addPowers d (rowWidth e u))
    (high : d' = spinDegree (fun _ => false)) (t : Bool → Top d') :
    ∃ b : laurentCycles d n, ∀ p, topSample _ (rowBetween e z u p d d' width b.val) = t p := by
  revert width t
  subst d'
  intro width t
  have h := width.symm.trans (doubled_face_width e u (fun _ => false) (fun _ => rfl))
  have he : d = spinDegree (addFace (numberedFace e u) (fun _ => false)) := by
    funext i
    exact add_right_cancel (congrFun h i)
  subst d
  exact unsigned_pair_onto e u _ (fun _ => rfl) z t

end Baxter.XYZ.Cech
