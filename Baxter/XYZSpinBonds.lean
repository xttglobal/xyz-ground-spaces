/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPhysicalBonds
import Baxter.XYZTriangularExchange

noncomputable section
open Matrix
namespace Baxter.XYZ

variable {A : Type*}

/-- The bilinear spin-k/2 interaction, formed from the sums of single-spin
operators at the two sites. -/
def spinBond (Jx Jy Jz : ℂ) (k : ℕ) (u v : A) : Matrix (Word (A × Fin k)) (Word (A × Fin k)) ℂ :=
  ∑ a : Fin k, ∑ b : Fin k, bondAt Jx Jy Jz (u,a) (v,b)

theorem spinBond_comm (Jx Jy Jz : ℂ) (k : ℕ) (u v : A) :
    spinBond Jx Jy Jz k u v = spinBond Jx Jy Jz k v u := by
  unfold spinBond
  rw [Finset.sum_comm]
  simp_rw [bondAt_comm Jx Jy Jz (u,_)]

private def tripleIndices (k : ℕ) : (Fin k × Fin k × Fin k) ≃ (Fin 3 → Fin k) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun p := (p 0,p 1,p 2)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

private theorem sum_select {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin k → Fin k → M) (i j : Fin 3) (hij : i ≠ j) :
    (∑ p : Fin 3 → Fin k, f (p i) (p j)) = k • (∑ a, ∑ b, f a b) := by
  rw [← (tripleIndices k).sum_comp (fun p => f (p i) (p j))]
  simp only [Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;> first | contradiction |
    (simp [tripleIndices,Matrix.cons_val, Finset.sum_nsmul] <;>
      rw [Finset.sum_comm])

theorem constituent_face_bonds [Fintype A] [DecidableEq A] (k : ℕ) (f : Face A) (Jx Jy Jz : ℂ) :
    (∑ p : Fin 3 → Fin k, liftFace (constituentFace f p) (triangle Jx Jy Jz)) =
      k • (spinBond Jx Jy Jz k (f 0) (f 1) + spinBond Jx Jy Jz k (f 1) (f 2) +
        spinBond Jx Jy Jz k (f 2) (f 0)) := by
  simp only [face_is_sum_of_bonds,Finset.sum_add_distrib,nsmul_add]
  change (∑ p : Fin 3 → Fin k, bondAt _ _ _ (f 0,p 0) (f 1,p 1)) +
    (∑ p : Fin 3 → Fin k, bondAt _ _ _ (f 1,p 1) (f 2,p 2)) +
    (∑ p : Fin 3 → Fin k, bondAt _ _ _ (f 2,p 2) (f 0,p 0)) = _
  rw [sum_select (fun a b => bondAt Jx Jy Jz (f 0,a) (f 1,b)) 0 1 (by decide),
    sum_select (fun a b => bondAt Jx Jy Jz (f 1,a) (f 2,b)) 1 2 (by decide),
    sum_select (fun a b => bondAt Jx Jy Jz (f 2,a) (f 0,b)) 2 0 (by decide)]
  rfl

/-- Every zero-temperature vector is an eigenvector of the *physical* isotropic
spin product at any pair of distinct sites of the same colour. -/
theorem triangular_same_colour_dot {x y k : ℕ} [NeZero x] [NeZero y]
    (hx : 3 ∣ x) (hy : 3 ∣ y) (hk : 0 < k) (z : ℝ) (hz : 0 < z) (hz' : z < 1)
    {ψ : Word (Cell x y × Fin k) → ℂ} (hψ : ψ ∈ triangularGround hx hy k z)
    (u v : Cell x y) (huv : u ≠ v) (hc : triColour hx hy u = triColour hx hy v) :
    spinBond 1 1 1 k u v *ᵥ ψ = ((k:ℂ)/2)^2 • ψ := by
  funext s
  have hpair (a b : Fin k) : (bondAt 1 1 1 (u,a) (v,b) *ᵥ ψ) s = ψ s/4 := by
    rw [isotropic_swap _ _ (fun h => huv (congrArg Prod.fst h))]
    have he := triangular_same_colour_swap hx hy hk z hz hz' hψ u v hc a b
    change ∀ t, ψ t = ψ (t ∘ Equiv.swap (u,a) (v,b)) at he
    rw [← he]
    ring
  simp [spinBond,Matrix.sum_mulVec,Finset.sum_apply,hpair,nsmul_eq_mul]
  ring

end Baxter.XYZ
