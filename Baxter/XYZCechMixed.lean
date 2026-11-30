/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechOrdinary
import Baxter.XYZCechAmbientBoxes
import Baxter.XYZCechPhysical
import Baxter.XYZKagomeCechRows
import Baxter.XYZCechTopComparison

/-! Mixed ordinary boxes with degree-zero spins at one omitted face
and Laurent residues at all remaining spins. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

def mixedDegree (R S : Fin n → Bool) (i : Fin n) : ℤ := if R i then 0 else spinDegree S i
def mixedPower (R : Fin n → Bool) (b : Fin n → Bool) (i : Fin n) : ℤ := if R i then 0 else exponent b i
def mixedQ (R : Fin n → Bool) : ℤ := ∑ i, if R i then 0 else 1
def mixedCell (R : Fin n → Bool) : List (Option Bool) :=
  List.ofFn (fun i => if R i then some false else none)

/-- The polynomial coordinates have exponent zero. Each residue spin
takes the full gap of its twist, including both bits at a doubled spin. -/
theorem mixed_box (R S : Fin n → Bool) (k : LaurentIndex n) :
    harmonicAt (axesAt (mixedDegree R S) k) (mixedQ R) ↔
      ∀ i, (if R i then k i = 0 else spinDegree S i < k i ∧ k i < 0) := by
  rw [axesAt,harmonicAt_ofFn]
  constructor
  · rintro ⟨h,_⟩ i
    have H := h i
    cases hr : R i <;> cases hs : S i <;> simp [mixedDegree,spinDegree,Axis.overlaps,Axis.missing,hr,hs] at H ⊢ <;> omega
  · intro h
    constructor
    · intro i
      have H := h i
      cases hr : R i <;> cases hs : S i <;> simp [mixedDegree,spinDegree,Axis.overlaps,Axis.missing,hr,hs] at H ⊢ <;> omega
    · apply Finset.sum_congr rfl
      intro i _
      have H := h i
      cases hr : R i <;> cases hs : S i <;> simp [mixedDegree,spinDegree,Axis.missing,hr,hs] at H ⊢ <;> omega

private theorem mixed_words_mem (R S : Fin n → Bool) (b : SpinWords S) :
    harmonicAt (axesAt (mixedDegree R S) (mixedPower R b.val)) (mixedQ R) := by
  apply (mixed_box ..).mpr
  intro i
  cases h : R i
  · have H := (wordEquiv S b).property i
    change spinDegree S i < exponent b.val i ∧ exponent b.val i < 0 at H
    simpa [mixedPower,h] using H
  · simp [mixedPower,h]

/-- The mixed Laurent boxes, including the three regular zero twists,
have exactly the spin-word basis on the doubled spectator sites. -/
def mixedWordEquiv (R S : Fin n → Bool) (apart : ∀ i, R i = true → S i = false) :
    SpinWords S ≃ {k : LaurentIndex n // harmonicAt (axesAt (mixedDegree R S) k) (mixedQ R)} where
  toFun b := ⟨mixedPower R b.val,mixed_words_mem R S b⟩
  invFun k := ⟨fun i => decide (k.val i = -2),fun i hi => by
    have H := (mixed_box ..).mp k.property i
    cases hr : R i <;> simp [spinDegree,hi,hr] at H ⊢ <;> omega⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    cases hr : R i
    · cases hb : b.val i <;> simp [mixedPower,exponent,hr,hb]
    · simp [mixedPower,hr,b.property i (apart i hr)]
  right_inv k := by
    apply Subtype.ext
    funext i
    have H := (mixed_box ..).mp k.property i
    cases hr : R i <;> cases hs : S i <;>
      simp [mixedPower,exponent,spinDegree,hr,hs] at H ⊢ <;> omega

theorem mixedPower_subtract (R S : Fin n → Bool) (f : Face (Fin n))
    (hR : ∀ j, R (f j) = false) (hS : ∀ j, S (f j) = false)
    (j : Triple) (b : SpinWords S) :
    mixedPower R b.val - faceExponent f j = mixedPower R (withTriple f S j b).val := by
  funext i
  cases hr : R i
  · simpa [mixedPower,hr] using congrFun (exponents_subtract f S hS j b) i
  · have hn (l : Fin 3) : i ≠ f l := fun he => Bool.noConfusion (hr.symm.trans (he ▸ hR l))
    simp [mixedPower,faceExponent,insertFace,hr,hn]

private theorem reads_mixed_ofFn (R : Fin n → Bool) (a : Fin n → Axis)
    (h : ∀ i, (if R i then (a i).overlaps else (a i).missing)) :
    readsBox (List.ofFn a) (mixedCell R) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.ofFn_succ,mixedCell,List.ofFn_succ]
    have hh := h 0
    constructor
    · cases hR : R 0
      · exact Or.inr ⟨rfl,by simpa [hR] using hh⟩
      · exact Or.inl ⟨rfl,by simpa [hR] using hh⟩
    · exact ih _ _ (fun i => h i.succ)

theorem reads_mixed (R S : Fin n → Bool) (k : LaurentIndex n)
    (h : harmonicAt (axesAt (mixedDegree R S) k) (mixedQ R)) :
    readsBox (axesAt (mixedDegree R S) k) (mixedCell R) := by
  apply reads_mixed_ofFn
  intro i
  have hh := (mixed_box R S k).mp h i
  cases hr : R i <;> simp [mixedDegree,Axis.overlaps,Axis.missing,hr] at hh ⊢ <;> omega

def mixedCoord (R S : Fin n → Bool) (v : (laurentColumn (mixedDegree R S)).space)
    (b : SpinWords S) : ℂ := sample _ (mixedCell R) v (mixedPower R b.val)

theorem mixedCoord_extract (R S : Fin n → Bool) (v : (laurentColumn (mixedDegree R S)).space)
    (b : SpinWords S) :
    mixedCoord R S v b = columnExtraction (mixedDegree R S) v (mixedPower R b.val) :=
  (extract_on_cell _ _ (reads_mixed R S _ (mixed_words_mem R S b)) _).symm

/-- The complete mixed row of ordinary cohomology has one scalar for
each spin word supported at the doubled sites. -/
theorem mixedCoord_exact (R S : Fin n → Bool) (apart : ∀ i, R i = true → S i = false)
    (v : laurentCycles (mixedDegree R S) (mixedQ R)) :
    (∀ b, mixedCoord R S v.val b = 0) ↔ v.val ∈ laurentBoundaries _ (mixedQ R) := by
  rw [← ordinary_kernel]
  constructor
  · intro h
    apply Subtype.ext
    ext k
    by_cases hk : harmonicAt (axesAt (mixedDegree R S) k) (mixedQ R)
    · obtain ⟨b,hb⟩ := (mixedWordEquiv R S apart).surjective ⟨k,hk⟩
      have he : mixedPower R b.val = k := congrArg Subtype.val hb
      change columnExtraction _ v.val k = 0
      rw [← he,← mixedCoord_extract,h]
    · exact (ordinaryProjection _ _ v).property k hk
  · intro hz b
    rw [mixedCoord_extract]
    exact congrArg (fun a : boxCoefficients _ _ => a.val (mixedPower R b.val)) hz

theorem mixedCoord_onto (R S : Fin n → Bool) (apart : ∀ i, R i = true → S i = false)
    (A : SpinWords S → ℂ) :
    ∃ v : laurentCycles (mixedDegree R S) (mixedQ R), ∀ b, mixedCoord R S v.val b = A b := by
  classical
  let f := mixedWordEquiv R S apart
  let vals : (Π₀ _ : LaurentIndex n, ℂ) := ∑ b : SpinWords S, DFinsupp.single (f b).val (A b)
  have coeff (b : SpinWords S) : vals (f b).val = A b := by
    change (∑ j : SpinWords S, DFinsupp.single (β := fun _ : LaurentIndex n => ℂ) (f j).val (A j)) (f b).val = A b
    rw [DFinsupp.finsetSum_apply,Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      apply DFinsupp.single_eq_of_ne
      exact fun he => hj (f.injective (Subtype.ext he.symm))
    · simp
  let val : boxCoefficients (mixedDegree R S) (mixedQ R) := ⟨vals,by
    intro k hk
    change (∑ j : SpinWords S, DFinsupp.single (β := fun _ : LaurentIndex n => ℂ) (f j).val (A j)) k = 0
    rw [DFinsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    exact DFinsupp.single_eq_of_ne (fun he => hk (he ▸ (f j).property))⟩
  obtain ⟨v,hv⟩ := ordinary_onto _ _ val
  refine ⟨v,fun b => ?_⟩
  rw [mixedCoord_extract]
  exact (congrArg (fun a : boxCoefficients _ _ => a.val (f b).val) hv).trans (coeff b)

theorem mixed_face_width (e : Fin n ≃ Edge x y) (u : Cell x y × Bool)
    (R S : Fin n → Bool) (hR : ∀ j, R (numberedFace e u j) = false)
    (hS : ∀ j, S (numberedFace e u j) = false) :
    mixedDegree R S = addPowers (mixedDegree R (addFace (numberedFace e u) S)) (rowWidth e u) := by
  funext i
  cases hr : R i
  · simpa [mixedDegree,addPowers,hr] using congrFun (doubled_face_width e u S hS) i
  · have hn (j : Fin 3) : e i ≠ honeycombFace u j := by
      intro he
      have hi : i = numberedFace e u j := e.eq_symm_apply.mpr he
      exact Bool.noConfusion (hr.symm.trans (hi ▸ hR j))
    simp [mixedDegree,addPowers,hr,rowWidth,hn]

theorem mixed_row_coeff (e : Fin n ≃ Edge x y) (u : Cell x y × Bool) (z : ℂ)
    (R S : Fin n → Bool) (hR : ∀ j, R (numberedFace e u j) = false)
    (hS : ∀ j, S (numberedFace e u j) = false)
    (width : mixedDegree R S = addPowers (mixedDegree R (addFace (numberedFace e u) S)) (rowWidth e u))
    (v : (laurentColumn (mixedDegree R (addFace (numberedFace e u) S))).space)
    (p : Bool) (b : SpinWords S) :
    mixedCoord R S (rowBetween e z u p _ _ width v) b =
      ∑ j : Triple, rows z p j * mixedCoord R (addFace (numberedFace e u) S) v
        (withTriple (numberedFace e u) S j b) := by
  unfold mixedCoord
  rw [sample_rowBetween,equation_coeff]
  simp only [mixedPower_subtract R S _ hR hS]

/-- A double at a nonincident face hits both parity rows in the mixed
ordinary cohomology group. The three constant axes remain on their affine
charts throughout this computation. -/
theorem mixed_two_row_onto (e : Fin n ≃ Edge x y) (u : Cell x y × Bool) (z : ℂ)
    (R S : Fin n → Bool) (hR : ∀ j, R (numberedFace e u j) = false)
    (hS : ∀ j, S (numberedFace e u j) = false)
    (apart : ∀ i, R i = true → S i = false)
    (width : mixedDegree R S = addPowers (mixedDegree R (addFace (numberedFace e u) S)) (rowWidth e u))
    (t : Bool → SpinWords S → ℂ) :
    ∃ v : laurentCycles (mixedDegree R (addFace (numberedFace e u) S)) (mixedQ R), ∀ p b,
      mixedCoord R S (rowBetween e z u p _ _ width v.val) b = t p b := by
  let f := numberedFace e u
  let h (b : SpinWords S) (p : Bool) := if p then t false b else -t true b
  let A (a : SpinWords (addFace f S)) := KoszulTensor.liftRows (h (forgetTriple f S a)) (split f a.val).1
  have hA (i) (hi : R i = true) : addFace f S i = false := by
    have hn (j) : i ≠ f j := fun he => Bool.noConfusion (hi.symm.trans (he ▸ hR j))
    simp [addFace,insertFace,hn,apart i hi]
  obtain ⟨v,hv⟩ := mixedCoord_onto R (addFace f S) hA A
  have ha (j : Triple) (b : SpinWords S) : A (withTriple f S j b) = KoszulTensor.liftRows (h b) j := by
    unfold A
    rw [forget_insert f S hS]
    change KoszulTensor.liftRows _ (split f (insertFace f j b.val)).1 = _
    rw [split_insertFace]
  refine ⟨v,?_⟩
  intro p b
  rw [mixed_row_coeff e u z R S hR hS width]
  change (∑ j : Triple, rows z p j * mixedCoord R (addFace f S) v.val (withTriple f S j b)) = t p b
  simp_rw [hv,ha]
  cases p
  · exact congrFun (KoszulTensor.contract_liftRows z (h b)) true
  · have hh := congrFun (KoszulTensor.contract_liftRows z (h b)) false
    simpa [KoszulTensor.contract_apply,KoszulTensor.coefficient,h,Finset.sum_neg_distrib] using
      congrArg Neg.neg hh

def mixedBaseline (d : LaurentIndex n) (R : Fin n → Bool) :
    (laurentColumn d).space →ₗ[ℂ] ℂ :=
  (Finsupp.lapply (mixedPower R (fun _ => false))).comp (sample d (mixedCell R))

theorem mixedBaseline_exact (d : LaurentIndex n) (R : Fin n → Bool) (hd : d = mixedDegree R (fun _ => false))
    (v : laurentCycles d (mixedQ R)) :
    mixedBaseline d R v.val = 0 ↔ v.val ∈ laurentBoundaries d (mixedQ R) := by
  subst d
  rw [← mixedCoord_exact R (fun _ => false) (fun _ _ => rfl) v]
  constructor
  · intro h b
    have he : b.val = (fun _ => false) := funext (fun i => b.property i rfl)
    change sample _ (mixedCell R) v.val (mixedPower R b.val) = 0
    rw [he]
    exact h
  · intro h
    exact h ⟨(fun _ => false),fun _ _ => rfl⟩

theorem mixed_pair_preimage (e : Fin n ≃ Edge x y) (u : Cell x y × Bool) (z : ℂ)
    (d d' : LaurentIndex n) (width : d' = addPowers d (rowWidth e u))
    (R : Fin n → Bool) (hR : ∀ j, R (numberedFace e u j) = false)
    (h : d' = mixedDegree R (fun _ => false)) (t : Bool → ℂ) :
    ∃ b : laurentCycles d (mixedQ R), ∀ p,
      mixedBaseline d' R (rowBetween e z u p d d' width b.val) = t p := by
  revert width
  subst d'
  intro width
  have h := width.symm.trans (mixed_face_width e u R (fun _ => false) hR (fun _ => rfl))
  have he : d = mixedDegree R (addFace (numberedFace e u) (fun _ => false)) := by
    funext i
    exact add_right_cancel (congrFun h i)
  subst d
  obtain ⟨v,hv⟩ := mixed_two_row_onto e u z R (fun _ => false) hR (fun _ => rfl)
    (fun _ _ => rfl) width (fun p _ => t p)
  exact ⟨v,fun p => hv p ⟨(fun _ => false),fun _ _ => rfl⟩⟩

end Baxter.XYZ.Cech
