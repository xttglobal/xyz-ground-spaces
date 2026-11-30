/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRefinementInput
import Baxter.XYZCechFiniteRows

noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ PhysicalRowIndex x y)

theorem boundary_at_vertex {T : Type*} [AddCommGroup T] (a : SpinCell → T) (c : SpinCell) (hc : none∉c) :
    cellBoundary a c=0 := by
  induction c generalizing a with
  | nil => rfl
  | cons b c ih =>
    cases b with
    | none => simp at hc
    | some b => exact ih _ (fun h => hc (List.mem_cons_of_mem _ h))

theorem raw_finite_named_support (d : LaurentIndex n) (b : TorusAlgebra n)
    (hb : b.coeff∈cellLaurent d (List.ofFn (fun _ : Fin n => some false))) :
    nameLaurent e b.coeff∈Supported {k | ∀ j,0≤k j} := by
  apply (Finsupp.mem_supported' ℂ _).mpr
  intro k hk
  change b.coeff (k ∘ e)=0
  apply hb
  intro h
  apply hk
  intro j
  have t := (((cellWeight_support _ _ _).mp h) (e.symm j)).1 rfl
  simpa [cellWeight,Function.comp_def] using t

variable [NeZero x] [NeZero y]

theorem finite_raw_boundary_mem (z : ℂ) (b : RawArray n k)
    (hb : rawAllowed e index (fun _=>some false) b) :
    finitePolynomial (nameLaurent e (((rawD e index z b) ∅).coeff))∈chartFaceIdeal z (fun _=>false) := by
  simp only [rawD,arrayD,arrayTerm,Finset.notMem_empty,if_false,Finset.filter_empty,Finset.card_empty,pow_zero,one_mul,
    AddMonoidAlgebra.coeff_sum,map_sum]
  apply Ideal.sum_mem
  intro i _
  rw [mul_comm,rawRows,refined_row_equation,numberedFace,pulled_equation]
  exact finite_equation_mem _ _ _ _ (raw_finite_named_support e _ _ (hb _))

/-- At the all-finite vertex the ambient primitive differs from the
finite two-open class by a polynomial combination of face rows. -/
theorem square_primitive_finite_congruence (z : ℂ) (a v : RawSquare n k)
    (reg : squareAllowed e index (fun _ => some false) a) (da : squareD e index z a=v) :
    finitePolynomial (nameLaurent e ((a.1 ∅).coeff))-finitePolynomial (nameLaurent e ((v.2.1 ∅).coeff))∈
      chartFaceIdeal z (fun _=>false) := by
  have eq := congrArg (fun t : RawSquare n k => t.2.1 ∅) da
  change a.1 ∅ - rawD e index z a.2.1 ∅ = v.2.1 ∅ at eq
  have H : a.1 ∅-v.2.1 ∅=rawD e index z a.2.1 ∅ := by rw [←eq,sub_sub_cancel]
  have reg' : rawAllowed e index (fun _=>some false) a.2.1 := by
    have he : principalCell false (fun _ : Fin n => some false)=(fun _ => some false) := rfl
    rw [←he]
    exact reg.2.1
  rw [←map_sub,←map_sub,←AddMonoidAlgebra.coeff_sub,H]
  exact finite_raw_boundary_mem e index z _ reg'

theorem cubical_primitive_residues {z : ℝ} (l : Collision.Normalized x y z) (A V : SpinCell → RawSquare n k)
    (sign : RawSquare n k →ₗ[ℂ] RawSquare n k)
    (reg : ∀ c,squareAllowed e index c (A (List.ofFn c)))
    (dA : ∀ c,c.length=n → squareD e index z (A c)+sign (cellBoundary A c)=V c)
    (hv : ∀ c : Honeycomb.Pinned x y, Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c)
      (finitePolynomial (nameLaurent e ((V (List.replicate n (some false))).2.1 ∅).coeff)) =
      Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c) (Collision.componentSection false (l c))) :
    ∀ c : Honeycomb.Pinned x y, Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c)
      (finitePolynomial (nameLaurent e ((A (List.replicate n (some false))).1 ∅).coeff)) =
      Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c) (Collision.componentSection false (l c)) := by
  let u : SpinCell := List.replicate n (some false)
  have he := dA u (by simp [u])
  rw [boundary_at_vertex A u (by simp [u]),map_zero,add_zero] at he
  have hreg : squareAllowed e index (fun _=>some false) (A u) := by
    simpa [u,List.ofFn_const] using reg (fun _=>some false)
  have hm := square_primitive_finite_congruence e index (z:ℂ) (A u) (V u) hreg he
  intro c
  have incl : chartFaceIdeal (z:ℂ) (fun _ => false) ≤ Collision.componentIdeal (z:ℂ) false c := le_sup_left
  exact (Ideal.Quotient.eq.mpr (incl hm)).trans (hv c)

end Baxter.XYZ.Cech
