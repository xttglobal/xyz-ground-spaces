/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCylinderExpectation
import Baxter.XYZPlaneMarginals
import Baxter.XYZSeparatedMixture

noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder Classical
namespace Baxter.XYZ

/-- The three sites in each reference cell have their indicated physical colours. -/
def referenceCells (k : ℕ) (hk : 0<k) (n : ℕ) : (Fin n × Fin 3) ↪ (Plane × Fin k) where
  toFun j := (((((3:ℤ)*(j.1.val:ℤ)+(j.2.val:ℤ):ℤ),0):Plane),⟨0,hk⟩)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have h' := congrArg (fun v : Plane × Fin k => (v.1.1:ℤ)) h
    change 3*(i.val:ℤ)+a.val=3*(j.val:ℤ)+b.val at h'
    have hi : i.val=j.val := by omega
    have ha : a.val=b.val := by omega
    exact Prod.ext (Fin.ext hi) (Fin.ext ha)

theorem reference_colour {k n : ℕ} (hk : 0<k) (j : Fin n × Fin 3) :
    planeColour (referenceCells k hk n j).1=j.2 := by
  change ((((3:ℤ)*(j.1.val:ℤ)+(j.2.val:ℤ)-0 : ℤ):ZMod 3))=j.2
  simp only [sub_zero,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  rw [show (3 : ZMod 3)=0 by decide,zero_mul,zero_add]
  exact ZMod.natCast_zmod_val (n:=3) j.2

private def flatten (n : ℕ) (C : Type*) :=
  (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.curry (Fin n) C Bool).symm
    (Equiv.curry (Fin n) C Bool).symm)

private theorem flatten_apply (n : ℕ) (C : Type*) (M : Matrix (Fin n → Word C) (Fin n → Word C) ℂ)
    (s t : Word (Fin n × C)) : flatten n C M s t = M (Function.curry s) (Function.curry t) := rfl

private def testWeight (P : Prop) : ℂ := @ite ℂ P (Classical.propDecidable P) 1 0

private theorem inflate_entry {I J V : Type*} [Fintype I] [Fintype J]
    [DecidableEq V] (e : I ↪ J) (A : I → Matrix V V ℂ) (s t : J → V) :
    siteTensor (inflate e A) s t = siteTensor A (s ∘ e) (t ∘ e) *
      testWeight (∀ i : {j // j∉Set.range e},s i.val=t i.val) := by
  classical
  let B := inflate e A
  have active (i) : B (e i)=A i := by simp [B,inflate]
  have off (i : {j // j∉Set.range e}) : B i.val=1 := by
    have hh : ¬ ∃ b,e b=i.val := i.2
    simp [B,inflate,hh]
  change (∏ i,B i (s i) (t i)) = (∏ i,A i (s (e i)) (t (e i))) * _
  rw [← Fintype.prod_subtype_mul_prod_subtype (·∈Set.range e)]
  congr 1
  · letI : Fintype (Set.range e) := Subtype.fintype _
    exact (Equiv.prod_comp e.toEquivRange (fun i => B i.val (s i.val) (t i.val))).symm.trans
      (Finset.prod_congr rfl (fun i _ => congrArg (fun M : Matrix V V ℂ => M (s (e i)) (t (e i))) (active i)))
  · simp only [off,Matrix.one_apply,Fintype.prod_boole,testWeight]
    split <;> simp_all

private theorem spectator_cells {n m : ℕ} {C : Type*} (e : Fin n ↪ Fin m) (s t : Word (Fin m × C)) :
    let j := e.prodMap (.refl C)
    (fun a : {x // x∉Set.range j} => s a.val) = (fun a : {x // x∉Set.range j} => t a.val) ↔
       ∀ i : {x // x∉Set.range e}, Function.curry s i.val = Function.curry t i.val := by
  let j := e.prodMap (.refl C)
  have inactive (i : Fin m) (c : C) : (i,c)∉Set.range j ↔ i∉Set.range e := by
    constructor
    · rintro H ⟨b,rfl⟩
      exact H ⟨(b,c),rfl⟩
    · rintro H ⟨b,hb⟩
      exact H ⟨b.1,congrArg Prod.fst hb⟩
  constructor
  · intro H i
    funext c
    exact congrFun H ⟨(i.val,c),(inactive i.val c).mpr i.2⟩
  · intro H
    funext a
    exact congrFun (H ⟨a.val.1,(inactive _ _).mp a.2⟩) a.val.2

private theorem cylinder_entry {I J : Type*} [Fintype J] (e : I ↪ J)
    (A : Matrix (Word I) (Word I) ℂ) (s t : Word J) :
    liftCylinder e A s t=A (s ∘ e) (t ∘ e) *
      testWeight ((fun a : {x // x∉Set.range e} => s a.val)=(fun a : {x // x∉Set.range e} => t a.val)) := by
  simp only [liftCylinder,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,wordSplit_apply,Matrix.one_apply,testWeight]
  split <;> simp_all

private theorem grouped_lift {n m : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (e : Fin n ↪ Fin m)
    (A : Fin n → Matrix (Word C) (Word C) ℂ) :
    liftCylinder (e.prodMap (.refl C)) (flatten n C (siteTensor A)) =
      flatten m C (siteTensor (inflate e A)) := by
  classical
  apply Matrix.ext
  intro s t
  let j := e.prodMap (.refl C)
  have cur (u : Word (Fin m × C)) : Function.curry (u ∘ j) = Function.curry u ∘ e := rfl
  calc
    _ = _ := cylinder_entry j (flatten n C (siteTensor A)) s t
    _ = siteTensor A (Function.curry s ∘ e) (Function.curry t ∘ e) *
        testWeight (∀ i : {x // x∉Set.range e},Function.curry s i.val=Function.curry t i.val) := by
      rw [flatten_apply,cur,cur]
      exact congrArg (_ * ·) (congrArg testWeight (propext (spectator_cells e s t)))
    _ = _ := (inflate_entry e A (Function.curry s) (Function.curry t)).symm

private abbrev asFlat (n : ℕ) := flatten n (Fin 3)

/-- The local expectations of a triangular frustration-free state on
three-colour cells satisfy exchangeability and all marginal identities. -/
def planeQuantumState {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z) :
    SymmetricQuantumState (Word (Fin 3)) where
  eval n := (localExpectation (ω.density (referenceCells k hk n))).comp (asFlat n).toLinearMap
  positive n A hA := expectation_nonneg (ω.positive _) (hA.submatrix _)
  normalized n := by
    change (ω.density _ * (asFlat n 1)).trace=1
    rw [show asFlat n 1=1 by ext s t; simp [asFlat,flatten,Matrix.one_apply,Function.curry_injective.eq_iff],Matrix.mul_one,ω.normalized]
  marginal {a b} e A := by
    let f := e.prodMap (.refl (Fin 3))
    have hc (i) : planeColour ((f.trans (referenceCells k hk b)) i).1 =
        planeColour (referenceCells k hk a i).1 := (reference_colour hk (f i)).trans (reference_colour hk i).symm
    have H := (ω.consistent (referenceCells k hk b) f).symm.trans
      (plane_marginal_exchange hk z hz hz' ω hω _ _ hc)
    change localExpectation (ω.density (referenceCells k hk b)) (asFlat b (siteTensor (inflate e A))) =
      localExpectation (ω.density (referenceCells k hk a)) (asFlat a (siteTensor A))
    rw [← grouped_lift,← partialDensity_dual,H]

end Baxter.XYZ
