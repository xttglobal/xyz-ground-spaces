/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCubicalRegularity

/-! Twisting the full cubical refinement square by any additional
spin character. Local exactness is unchanged after trivializing the
extra line in the original cell. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

def twistedRawAllowed (a : LaurentIndex n) (t : Fin n → Option Bool) (v : RawArray n k) : Prop :=
  ∀ S,(v S).coeff∈cellLaurent (spinTwist e index S+a) (List.ofFn t)

def twistedSquareAllowed (a : LaurentIndex n) (c : Fin n → Option Bool) (v : RawSquare n k) : Prop :=
  twistedRawAllowed e index a c v.1 ∧ twistedRawAllowed e index a (principalCell false c) v.2.1 ∧
    twistedRawAllowed e index a (principalCell true c) v.2.2.1 ∧ twistedRawAllowed e index a (overlapCell n) v.2.2.2

private theorem character_allowed (d a j : LaurentIndex n) {c t : Fin n → Option Bool} (h : Refines c t) :
    cellAllowed (axesAt d j) (List.ofFn t) ↔ cellAllowed (axesAt (d+a) (cellWeight a c+j)) (List.ofFn t) := by
  rw [cellWeight_support,cellWeight_support]
  constructor <;> intro H i <;> constructor
  all_goals intro e
  · simpa [cellWeight,e,h i false e] using (H i).1 e
  · have E := (H i).2 e; simp [cellWeight,e,h i true e] at E ⊢; omega
  · simpa [cellWeight,e,h i false e] using (H i).1 e
  · have E := (H i).2 e; simp [cellWeight,e,h i true e] at E ⊢; omega

private theorem raw_twist_eq (a : LaurentIndex n) {c t : Fin n → Option Bool} (h : Refines c t) (v : RawArray n k) :
    twistedRawAllowed e index a t v ↔ rawAllowed e index t (spinCharacter (-cellWeight a c) • v) := by
  let u := cellWeight a c
  have coeff (S : Finset (Fin k)) (j : LaurentIndex n) :
      ((spinCharacter (-u) • v) S).coeff j=(v S).coeff (u+j) := by
    change (AddMonoidAlgebra.single (-u) 1*v S).coeff j=_
    rw [AddMonoidAlgebra.coeff_single_mul_apply,one_mul,neg_neg]
  constructor
  · intro H S j hj
    rw [coeff]
    exact H S _ (fun he => hj ((character_allowed (spinTwist e index S) a j h).mpr he))
  · intro H S j hj
    have eq : u+(-u+j)=j := add_neg_cancel_left _ _
    have K := H S (-u+j) (fun he => hj (eq ▸ (character_allowed (spinTwist e index S) a (-u+j) h).mp he))
    rwa [coeff,eq] at K

private theorem square_twist_eq (a : LaurentIndex n) (c : Fin n → Option Bool) (v : RawSquare n k) :
    twistedSquareAllowed e index a c v ↔ squareAllowed e index c (spinCharacter (-cellWeight a c) • v) := by
  have refl : Refines c c := fun _ _ h => h
  have full : Refines c (overlapCell n) := fun _ _ h => by simp [overlapCell] at h
  exact and_congr (raw_twist_eq e index a refl _) (and_congr (raw_twist_eq e index a (principal_refines false c) _)
    (and_congr (raw_twist_eq e index a (principal_refines true c) _) (raw_twist_eq e index a full _)))

private theorem squareD_smul (z : ℂ) (u : TorusAlgebra n) (v : RawSquare n k) :
    squareD e index z (u • v)=u • squareD e index z v := by
  have raw (b : RawArray n k) : rawD e index z (u • b)=u • rawD e index z b :=
    (LocalKoszul.arrayLinear_apply _ _).symm.trans ((LocalKoszul.arrayLinear _).map_smul u b |>.trans (congrArg (u • ·) (LocalKoszul.arrayLinear_apply _ _)))
  simp only [squareD,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,raw,smul_sub,smul_add]

private theorem squareParity_smul (u : TorusAlgebra n) (v : RawSquare n k) :
    squareParity (u • v)=u • squareParity v := by
  have raw (b : RawArray n k) : rawParity (u • b)=u • rawParity b := by
    funext S; change (-1:ℂ)^S.card • (u*b S)=u*((-1:ℂ)^S.card • b S)
    rw [Algebra.smul_def,Algebra.smul_def]; ring
  simp only [squareParity,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,raw,smul_neg]

private theorem twisted_raw_refines (a : LaurentIndex n) {c t : Fin n → Option Bool} (h : Refines c t) (v : RawArray n k)
    (hg : twistedRawAllowed e index a c v) : twistedRawAllowed e index a t v := by
  intro S j hj
  apply hg S j
  intro hc
  apply hj
  apply (cellWeight_support _ _ _).mpr
  have H := (cellWeight_support _ _ _).mp hc
  intro i
  exact ⟨fun ht => by simpa [cellWeight,ht,h i false ht] using (H i).1 (h i false ht),
    fun ht => by simpa [cellWeight,ht,h i true ht] using (H i).2 (h i true ht)⟩

private theorem twistPrincipal {c t : Fin n → Option Bool} (h : Refines c t) (b : Bool) :
    Refines (principalCell b c) (principalCell b t) := by
  intro i s hs
  unfold principalCell at hs ⊢
  by_cases ht : t i=some (!b)
  · simp [ht] at hs
  · rw [if_neg ht] at hs
    rw [h i s hs]
    have ne : s≠ !b := by simpa [hs] using ht
    simp [ne]

private def twistedSupport (a : LaurentIndex n) (c : Fin n → Option Bool) : Submodule ℂ (RawSquare n k) :=
  (squareSupport e index c).comap ((spinCharacter (-cellWeight a c) •
    (LinearMap.id : RawSquare n k →ₗ[TorusAlgebra n] RawSquare n k)).restrictScalars ℂ)

private theorem twistedSupport_iff (a : LaurentIndex n) (c : Fin n → Option Bool) (v : RawSquare n k) :
    v∈twistedSupport e index a c ↔ twistedSquareAllowed e index a c v := (square_twist_eq e index a c v).symm

variable [NeZero x] [NeZero y]

/-- Every closed, doubly twisted fourfold total cochain has a regular
primitive over the original physical product cover. -/
theorem twisted_square_primitive (z : ℂ) (hz : z^2≠1) (a : LaurentIndex n) (v : SpinCell → RawSquare n k)
    (reg : ∀ c,twistedSquareAllowed e index a c (v (List.ofFn c)))
    (closed : ∀ c,c.length=n → cubicalTotal (squareLinear e index z) squareSign v c=0) :
    ∃ w : SpinCell → RawSquare n k,(∀ c,twistedSquareAllowed e index a c (w (List.ofFn c))) ∧
      ∀ c,c.length=n → cubicalTotal (squareLinear e index z) squareSign w c=v c := by
  let K (c : SpinCell) : Submodule ℂ (RawSquare n k) := if h : c.length=n then twistedSupport e index a (cellAt c h) else ⊥
  have HK {c : SpinCell} (h : c.length=n) : K c=twistedSupport e index a (cellAt c h) := dif_pos h
  have localExact (c : Fin n → Option Bool) (b : RawSquare n k) (hb : b∈twistedSupport e index a c)
      (hd : squareLinear e index z b=0) : ∃ r,r∈twistedSupport e index a c ∧ squareLinear e index z r=b := by
    let w := cellWeight a c
    let L := spinCharacter (-w)
    let R := spinCharacter w
    have RL : R*L=1 := by simp [R,L,spinCharacter,AddMonoidAlgebra.single_mul_single]; rfl
    have LR : L*R=1 := (mul_comm _ _).trans RL
    obtain ⟨u,hu,he⟩ := raw_cell_exact e index z hz c (L • b) hb (by rw [squareD_smul,show squareD e index z b=0 from hd,smul_zero])
    refine ⟨R • u,?_,?_⟩
    · change L • (R • u)∈squareSupport e index c
      rw [smul_smul,LR,one_smul]; exact hu
    · change squareD e index z (R • u)=b
      rw [squareD_smul,he,smul_smul,RL,one_smul]
  obtain ⟨w,hw,he⟩ := cubical_regular_primitive n (squareLinear e index z) squareSign (squareLinear_square e index z)
    (squareLinear_anti e index z) K (fun h hc => by
      rw [HK hc,HK (h.length.trans hc)]
      intro b hb
      rw [twistedSupport_iff] at hb ⊢
      let f := h.refines hc
      exact ⟨twisted_raw_refines _ _ a f _ hb.1,twisted_raw_refines _ _ a (twistPrincipal f false) _ hb.2.1,
        twisted_raw_refines _ _ a (twistPrincipal f true) _ hb.2.2.1,hb.2.2.2⟩)
    (fun c h b hb => by
      rw [HK h] at hb ⊢
      let u := spinCharacter (-cellWeight a (cellAt c h))
      have H := squareSupport_stable e index z (cellAt c h) (u • b) hb
      change u • squareD e index z b∈squareSupport e index (cellAt c h) ∧ u • squareParity b∈squareSupport e index (cellAt c h)
      rw [←squareD_smul,←squareParity_smul]; exact H)
    (fun c h => by rw [HK h]; exact localExact _)
    v (fun c h => by rw [HK h,twistedSupport_iff]; have H := reg (cellAt c h); rwa [cellAt_list] at H) closed
  refine ⟨w,fun c => ?_,he⟩
  have h := hw (List.ofFn c) List.length_ofFn
  rw [HK List.length_ofFn,twistedSupport_iff] at h
  have eq : cellAt (List.ofFn c) List.length_ofFn=c := by funext i; simp [cellAt]
  rwa [eq] at h

end Baxter.XYZ.Cech
