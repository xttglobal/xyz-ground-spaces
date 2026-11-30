/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTriangularBonds
import Baxter.XYZTrialVectors

noncomputable section
namespace Baxter.XYZ

private def threeArgs (k : ℕ) : Fin k × Fin k × Fin k ≃ (Fin 3 → Fin k) :=
  ⟨fun p => ![p.1,p.2.1,p.2.2],fun p => (p 0,p 1,p 2),fun _ => rfl,
    fun _ => by funext i; fin_cases i <;> rfl⟩

private theorem sum_one_index (k : ℕ) (j : Fin 3) (F : Fin k → ℝ) :
    (∑ p : Fin 3 → Fin k, F (p j)) = (k:ℝ)^2 * ∑ a,F a := by
  rw [← Equiv.sum_comp (threeArgs k) (fun p => F (p j))]
  simp only [Fintype.sum_prod_type]
  fin_cases j <;> simp [threeArgs,Matrix.cons_val,nsmul_eq_mul, ← Finset.mul_sum] <;> ring

/-- Each constituent belongs to six elementary faces and occurs in k² choices
of active constituents on each of those faces. -/
theorem sum_face_incidence {x y : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y) (k : ℕ)
    (F : (Cell x y × Fin k) → ℝ) :
    (∑ t : (Cell x y × Bool) × (Fin 3 → Fin k), ∑ j, F (triangularConstituents hx hy t j)) =
      6 * (k:ℝ)^2 * ∑ i,F i := by
  let G (v : Cell x y) := ∑ a, F (v,a)
  have H (v : Cell x y × Bool) : (∑ p : Fin 3 → Fin k, ∑ j, F (triangularConstituents hx hy (v,p) j)) =
      (k:ℝ)^2 * ∑ j, G (triSites v j) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => sum_one_index k j (fun a => F (triSites v j,a))
  have shift (d : Cell x y) : (∑ u : Cell x y, G (u+d)) = ∑ u,G u :=
    Equiv.sum_comp (Equiv.addRight d) G
  have south (u : Cell x y) : (∑ j, G (triSites (u,true) j)) =
      G u + G (u+(-1,0)) + G (u+(0,-1)) := by
    rcases u with ⟨u,v⟩
    simp [Fin.sum_univ_three,triSites,Matrix.cons_val,Prod.mk_add_mk,add_assoc]
  have north (u : Cell x y) : (∑ j, G (triSites (u,false) j)) =
      G u + G (u+(1,0)) + G (u+(0,1)) := by
    rcases u with ⟨u,v⟩
    simp [Fin.sum_univ_three,triSites,Matrix.cons_val,Prod.mk_add_mk,add_assoc]
  rw [Fintype.sum_prod_type]
  simp_rw [H]
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,south,north,Finset.sum_add_distrib,shift]
  conv_rhs => rw [Fintype.sum_prod_type]
  change _ = 6 * (k:ℝ)^2 * ∑ u,G u
  ring

end Baxter.XYZ
