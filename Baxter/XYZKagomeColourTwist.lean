/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechExterior
import Baxter.XYZKagomeNormalizationRestriction
import Baxter.XYZKagomeRefinementSymbols
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! Torus evaluation of spin-line transition factors on one ordered
colouring component. Each physical row uses every colour once. -/
noncomputable section
namespace Baxter.XYZ.Cech
open Collision

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y)
variable (index : Fin k ≃ (Cell x y × Bool) × Bool)

private theorem colour_width (col : Colouring x y) (v : Cell x y × Bool) (d : Fin 3) :
    ∑ i ∈ (Finset.univ.filter (fun i : Fin n => col.val (e i)=d)),(rowWidth e v i : ℤ)=1 := by
  let f := honeycombFace v
  let C := Equiv.ofBijective (col.val ∘ f) (Finite.injective_iff_bijective.mp (col.property v))
  let j := C.symm d
  let t := e.symm (f j)
  have ct : col.val (e t)=d := by
    rw [show e t=f j from e.apply_symm_apply _]; exact C.apply_symm_apply d
  rw [Finset.sum_eq_single t]
  · have allj (i : Fin 3) : rowWidth e v (e.symm (f i))=1 := by fin_cases i <;> simp [rowWidth,f]
    exact_mod_cast allj j
  · intro b hb ne
    have cb := (Finset.mem_filter.mp hb).2
    have no (i : Fin 3) : e b ≠ f i := by
      intro h
      have eq : i=j := C.injective (by change col.val (f i)=col.val (f j); rw [←h,cb]; exact (C.apply_symm_apply d).symm)
      exact ne (e.eq_symm_apply.mpr (eq ▸ h))
    simp [rowWidth,←show f=honeycombFace v from rfl,no]
  · simp [ct]

theorem component_spin_degree [NeZero x] [NeZero y] (col : Colouring x y) (s : Finset (Fin k)) (d : Fin 3) :
    ∑ i ∈ (Finset.univ.filter (fun i : Fin n => col.val (e i)=d)),spinTwist e index s i=
      (x*y:ℕ)- (s.card:ℤ) := by
  let S := Finset.univ.filter (fun i : Fin n => col.val (e i)=d)
  have card : S.card=x*y := by
    rw [←colour_class_card col d]
    have eq : S.map e.toEmbedding=colourSites col.val d := by ext i; simp [S,colourSites]
    rw [←eq,Finset.card_map]
  simp only [spinTwist,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Finset.sum_comm]
  simp only [colour_width,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact congrArg (fun a : ℕ => (a:ℤ)-s.card) card

variable {N : ℕ}

def spinEvaluation (t : Fin N → ℂˣ) : TorusAlgebra N →ₐ[ℂ] ℂ :=
  let g : Multiplicative (LaurentIndex N) →* ℂ :=
    { toFun := fun j => ↑(∏ i,t i ^ (j.toAdd i))
      map_one' := by simp
      map_mul' := fun j l => by simp [zpow_add,Finset.prod_mul_distrib] }
  { toRingHom := AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ) g (fun _ _ => Commute.all _ _)
    commutes' := fun r => by
      change AddMonoidAlgebra.liftNCRingHom _ g _ (AddMonoidAlgebra.single 0 r)=r
      simp }

theorem spinEvaluation_single (t : Fin N → ℂˣ) (j : LaurentIndex N) (r : ℂ) :
    spinEvaluation t (AddMonoidAlgebra.single j r)=r*↑(∏ i,t i^j i) := by simp [spinEvaluation]

theorem component_transition_one [NeZero x] [NeZero y] (col : Colouring x y)
    (t : Fin 3 → ℂˣ) (s : Finset (Fin k)) (hs : s.card=x*y) :
    spinEvaluation (fun i => t (col.val (e i))) (AddMonoidAlgebra.single (spinTwist e index s) 1)=1 := by
  rw [spinEvaluation_single,one_mul]
  have eq : (∏ i,t (col.val (e i))^spinTwist e index s i)=1 := by
    rw [←Finset.prod_fiberwise (Finset.univ : Finset (Fin n)) (fun i => col.val (e i))]
    apply Finset.prod_eq_one
    intro d _
    have degree := component_spin_degree e index col s d
    rw [hs,sub_self] at degree
    calc
      _=∏ i ∈ Finset.univ.filter (fun i : Fin n => col.val (e i)=d),t d^spinTwist e index s i := by
        apply Finset.prod_congr rfl
        intro i h
        rw [(Finset.mem_filter.mp h).2]
      _=t d ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n => col.val (e i)=d),spinTwist e index s i) := by
        generalize Finset.univ.filter (fun i : Fin n => col.val (e i)=d)=S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S h ih => rw [Finset.prod_insert h,Finset.sum_insert h,zpow_add,ih]
      _=1 := by rw [degree,zpow_zero]
  rw [eq,Units.val_one]

end Baxter.XYZ.Cech
