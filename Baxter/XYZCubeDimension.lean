/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSymmetricCube
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace Baxter.XYZ

abbrev Box (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)

def indexBox (n i j k : ℕ) : Box n := (Fin.ofNat _ i, Fin.ofNat _ j, Fin.ofNat _ k)

def readBox {n : ℕ} (w : Box n → ℂ) : Coeff := fun i j k => w (indexBox n i j k)

def cubeSpace (z : ℂ) (n : ℕ) : Submodule ℂ (Box n → ℂ) where
  carrier := {w | CubeRows z n (readBox w)}
  zero_mem' := by intro i _ j _ k _; simp [readBox]
  add_mem' := by
    intro a b ha hb i hi j hj k hk
    obtain ⟨fa,ga⟩ := ha i hi j hj k hk
    obtain ⟨fb,gb⟩ := hb i hi j hj k hk
    dsimp [readBox] at *
    exact ⟨by linear_combination fa+fb, by linear_combination ga+gb⟩
  smul_mem' := by
    intro c a ha i hi j hj k hk
    obtain ⟨fa,ga⟩ := ha i hi j hj k hk
    dsimp [readBox] at *
    exact ⟨by linear_combination c*fa, by linear_combination c*ga⟩

private def shellIndex (n : ℕ) (j : Fin n × Fin 6) : Box n :=
  let r := j.1.val + 1
  ![indexBox n r 0 0, indexBox n r 0 1, indexBox n 0 0 r, indexBox n 0 1 r,
    indexBox n 0 r 0, indexBox n 1 r 0] j.2

/-- The physical symmetric coefficient array has at most 6n degrees of freedom. -/
theorem cube_dimension_le (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 0 < n) :
    Module.finrank ℂ (cubeSpace z n) ≤ 6*n := by
  let E : cubeSpace z n →ₗ[ℂ] ((Fin n × Fin 6) → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (shellIndex n)).comp (cubeSpace z n).subtype
  have hE : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro v h
    have ha (r : ℕ) (hr : 0 < r) (hrn : r ≤ n) : shellData (readBox v.val) r = 0 := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      funext a
      have he := congrFun h ((⟨u,by omega⟩ : Fin n),a)
      change v.val (shellIndex n (⟨u,by omega⟩, a)) = 0 at he
      fin_cases a <;> exact he
    have hv := cube_zero_of_shells z hz n hn _ v.property ha
    ext ⟨i,j,k⟩
    change v.val (i,j,k) = 0
    simpa only [readBox, indexBox, Fin.ofNat_val_eq_self] using
      hv i.val (by omega) j.val (by omega) k.val (by omega)
  simpa [Module.finrank_pi, Fintype.card_prod, Nat.mul_comm] using
    LinearMap.finrank_le_finrank_of_injective hE

end Baxter.XYZ
