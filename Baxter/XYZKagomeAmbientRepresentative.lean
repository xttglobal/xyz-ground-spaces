/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAmbientDiagonal
import Baxter.XYZKagomeRefinementEndpoint
import Baxter.XYZKagomeRawSquareOperators
import Baxter.XYZCechFiniteBoundary

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ PhysicalRowIndex x y)
variable [NeZero x] [NeZero y]

private def ambientRead (s : Finset (Fin k)) : RawSquare n k →+ Laurent (Fin n) where
  toFun a := (a.1 s).coeff
  map_zero' := rfl
  map_add' _ _ := rfl

theorem raw_primitive_ambient {z : ℝ} (l : Collision.Normalized x y z) (w v : SpinCell → RawSquare n k)
    (reg : ∀ c,squareAllowed e index c (w (List.ofFn c)))
    (dw : ∀ c,c.length=n → cubicalTotal (squareLinear e index z) squareSign w c=v c)
    (zero : ∀ c,(v c).1=0)
    (hv : ∀ c : Honeycomb.Pinned x y,Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c)
      (finitePolynomial (nameLaurent e ((v (List.replicate n (some false))).2.1 ∅).coeff)) =
      Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c) (Collision.componentSection false (l c))) :
    ∃ u : (physicalColumns e index (z:ℂ)).totalCycles 0,∀ c : Honeycomb.Pinned x y,
      Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c) (finiteRead e index (z:ℂ) u.val) =
      Ideal.Quotient.mk (Collision.componentIdeal (z:ℂ) false c) (Collision.componentSection false (l c)) := by
  have hr (c : SpinCell) (hc : c.length=n) (s : Finset (Fin k)) :
      ((w c).1 s).coeff∈cellLaurent (spinTwist e index s) c := by
    obtain ⟨b,hb⟩ : ∃ b : Fin n → Option Bool,List.ofFn b=c := by
      subst n
      exact ⟨c.get,List.ofFn_get c⟩
    rw [←hb]
    exact (reg b).1 s
  have hd (c : SpinCell) (hc : c.length=n) (s : Finset (Fin k)) :
      (-1:ℂ)^s.card • cellBoundary (fun t => ((w t).1 s).coeff) c + (rawD e index (z:ℂ) (w c).1 s).coeff=0 := by
    have h := congrArg (ambientRead (n:=n) s) (dw c hc)
    change ((rawD e index (z:ℂ) (w c).1 s)+((-1:ℂ)^s.card • (cellBoundary w c).1 s)).coeff=((v c).1 s).coeff at h
    have hb := cellBoundary_hom (ambientRead (n:=n) s) w c
    change cellBoundary (fun t => ((w t).1 s).coeff) c=((cellBoundary w c).1 s).coeff at hb
    rw [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_smul,←hb,zero,Pi.zero_apply,AddMonoidAlgebra.coeff_zero] at h
    rw [add_comm]
    exact h
  obtain ⟨u,hu⟩ := raw_ambient_cycle e index (z:ℂ) (fun c => (w c).1) hr hd
  refine ⟨u,?_⟩
  have ha := cubical_primitive_residues e index l w v squareSign reg dw hv
  intro c
  change Ideal.Quotient.mk _ (finitePolynomial (nameLaurent e (zeroSample _ (u.val 0 ∅))))=_
  rw [hu]
  exact ha c

end Baxter.XYZ.Cech
