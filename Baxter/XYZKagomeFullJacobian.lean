/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeExterior
import Baxter.XYZKagomePhysicalGerms

/-! The complementary exterior test in the full ambient product, with
two physical row coefficients on both honeycomb sublattices. -/
noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace Baxter.XYZ
open Collision

def sampleValues (s : ℂ) : Fin 3 → ℂ := ![0,s,-s]

def rawColumns (z s : ℂ) : Fin 3 → RowPair := ![(0,1-z^2),(-s,1),(s,1)]

private theorem raw_column (z s : ℂ) (hs : s^2=z) (i : Fin 3) :
    let q := sampleValues s
    let v := Function.update q i (q i+1)
    (firstRow z v-firstRow z q,secondRow z v-secondRow z q)=rawColumns z s i := by
  dsimp only
  fin_cases i <;> apply Prod.ext <;>
    simp [firstRow,secondRow,Function.update,sampleValues,rawColumns] <;>
    ring_nf; rw [hs]; ring

variable {x y : ℕ}

/-- The coordinate derivative of each incident physical row is computed
as an exact first difference, since every row is multilinear. -/
theorem full_face_jacobian (z s : ℂ) (hs : s^2=z) (c : Edge x y → Fin 3) (hc : Proper c)
    (π : Equiv.Perm (Fin 3)) (v : Cell x y × Bool) (j : Fin 3) :
    let f := honeycombFace v
    let t := sampleValues s ∘ π ∘ c
    let u := Function.update t (f j) (t (f j)+1)
    let displacement (p : Bool) := aeval u (chartFaceRow z (fun _ => false) v p) -
      aeval t (chartFaceRow z (fun _ => false) v p)
    (displacement false,displacement true)=rawColumns z s (π (c (f j))) := by
  let f := honeycombFace v
  let A := (Equiv.ofBijective (c ∘ f) (Finite.injective_iff_bijective.mp (hc v))).trans π
  let q := sampleValues s
  let t := q ∘ π ∘ c
  let u := Function.update t (f j) (t (f j)+1)
  have eqn : u ∘ f=Function.update q (A j) (q (A j)+1) ∘ A := by
    funext k
    by_cases h : k=j
    · subst k; simp [u,t,A,Function.comp_def]
    · change Function.update t (f j) _ (f k)=Function.update q (A j) _ (A k)
      rw [Function.update_of_ne (f.injective.ne h),Function.update_of_ne (A.injective.ne h)]
      rfl
  have base : t ∘ f=q ∘ A := rfl
  have h := raw_column z s hs (A j)
  change (_-_,_-_)=_
  rw [uniform_chart_row,uniform_chart_row,uniform_chart_row,uniform_chart_row]
  change (firstRow z (u ∘ f)-firstRow z (t ∘ f),secondRow z (u ∘ f)-secondRow z (t ∘ f))=_
  rw [eqn,base,(ordered_row_eq _ _ A).1,(ordered_row_eq _ _ A).1,
    (ordered_row_eq _ _ A).2,(ordered_row_eq _ _ A).2]
  exact h

def fullJacobianFunctional (z s : ℂ) (c : Edge x y → Fin 3) (π : Equiv.Perm (Fin 3)) (e : Edge x y) :
    ((Cell x y × Bool) → RowPair) →ₗ[ℂ] ℂ where
  toFun l := pairContract (l (e.1,false)+l (whiteEnd e,true)) (rawColumns z s (π (c e)))
  map_add' a b := by simp [pairContract]; ring
  map_smul' r a := by simp [pairContract]; ring

theorem full_common_jacobian {z s : ℂ} (hs : s≠0) (hz : 1-z^2≠0) (c : Edge x y → Fin 3)
    (l : (Cell x y × Bool) → RowPair) :
    (∀ π e,fullJacobianFunctional z s c π e l=0) ↔
      ∀ e : Edge x y,l (e.1,false)+l (whiteEnd e,true)=0 := by
  constructor
  · intro H e
    let L := l (e.1,false)+l (whiteEnd e,true)
    have zero (j : Fin 3) : pairContract L (rawColumns z s j)=0 := by
      have he := H (Equiv.swap (c e) j) e
      change pairContract L (rawColumns z s (Equiv.swap (c e) j (c e)))=0 at he
      rwa [Equiv.swap_apply_left] at he
    have a := zero 0
    have b := zero 2
    change L.1*0+L.2*(1-z^2)=0 at a
    change L.1*s+L.2*1=0 at b
    have h₂ : L.2=0 := (mul_eq_zero.mp (by simpa using a)).resolve_right hz
    apply Prod.ext
    · exact (mul_eq_zero.mp (by simpa [h₂] using b : L.1*s=0)).resolve_right hs
    · exact h₂
  · intro he π e
    change pairContract _ _=0
    rw [he]
    simp [pairContract]

/-- The intersection of the m-fold exterior images of the full physical
Jacobian relation fibres vanishes on a colouring component. -/
theorem full_jacobian_exterior_vanish [NeZero x] [NeZero y] (hx : 2≤x) (hy : 2≤y)
    (z s : ℂ) (hs : s≠0) (hz : 1-z^2≠0) (c : Edge x y → Fin 3) :
    Finset.univ.inf (fun π : Equiv.Perm (Fin 3) => exteriorSubspace (x*y)
      (⨅ e : Edge x y,LinearMap.ker (fullJacobianFunctional z s c π e)))=⊥ := by
  classical
  let P (π : Equiv.Perm (Fin 3)) := ⨅ e : Edge x y,LinearMap.ker (fullJacobianFunctional z s c π e)
  let T := Finset.univ.inf P
  change Finset.univ.inf (fun π => exteriorSubspace (x*y) (P π))=⊥
  rw [← exterior_finset_inf]
  change exteriorSubspace (x*y) T=⊥
  have rel (l : T) (e : Edge x y) : l.val (e.1,false) = -l.val (whiteEnd e,true) := by
    apply eq_neg_of_add_eq_zero_left
    apply (full_common_jacobian hs hz c l.val).mp _ e
    intro π d
    have hp : T ≤ P π := Finset.inf_le (Finset.mem_univ π)
    exact (Submodule.mem_iInf _).mp (hp l.property) d
  have white (l : T) (u : Cell x y) : l.val (u,true)=l.val ((0,0),true) := by
    apply white_assignment_constant_of_neighbours (fun b => l.val (b,true)) _ u
    intro b
    exact ⟨neg_injective ((rel l (b,0)).symm.trans (rel l (b,1))),
      neg_injective ((rel l (b,1)).symm.trans (rel l (b,2)))⟩
  let E : T →ₗ[ℂ] RowPair := (LinearMap.proj ((0,0),true)).comp T.subtype
  have inj : Function.Injective E := by
    intro l m eq
    apply Subtype.ext
    funext a
    rcases a with ⟨u,b⟩
    cases b
    · exact (rel l (u,0)).trans ((congrArg Neg.neg ((white l _).trans (eq.trans (white m _).symm))).trans (rel m (u,0)).symm)
    · exact (white l u).trans (eq.trans (white m u).symm)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  have xy := Nat.mul_le_mul hx hy
  have pair : Module.finrank ℂ RowPair=2 := by simp [RowPair,Module.finrank_prod]
  have hm : Module.finrank ℂ T<x*y := by omega
  haveI : Subsingleton (⋀[ℂ]^(x*y) T) := Module.finrank_zero_iff.mp (by
    rw [exteriorPower.finrank_eq,Nat.choose_eq_zero_of_lt hm])
  apply le_antisymm _ bot_le
  rintro _ ⟨v,rfl⟩
  rw [Subsingleton.elim v 0,map_zero]
  exact Submodule.zero_mem _

end Baxter.XYZ
