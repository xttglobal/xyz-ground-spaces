/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSpinBonds

noncomputable section
open Matrix
namespace Baxter.XYZ

variable {A M : Type*} [Fintype A] [AddCommGroup A] [AddCommMonoid M]

private theorem bond_translate (B : A → A → M) (a b : A) :
    (∑ u, B (u+a) (u+b)) = ∑ u, B u (u+(b-a)) := by
  convert Equiv.sum_comp (Equiv.addRight a) (fun u => B u (u+(b-a))) using 1
  apply Finset.sum_congr rfl
  intro u _
  change B (u+a) (u+b) = B (u+a) (u+a+(b-a))
  congr 1
  abel

private def facePairs (B : A → A → M) (d f : A) (u : A) :=
  B u (u+d) + B (u+d) (u+f) + B (u+f) u

private theorem count_both_faces (B : A → A → M) (hs : ∀ u v, B u v=B v u) (d f : A) :
    (∑ u, (facePairs B d f u + facePairs B (-d) (-f) u)) =
      2 • (∑ u, (B u (u+d) + B u (u+f) + B u (u+(d-f)))) := by
  have rev (a : A) : (∑ u, B u (u + -a)) = ∑ u, B u (u+a) := by
    simp_rw [hs ( _ : A) (_ + -a)]
    simpa using bond_translate B (-a) 0
  have up : (∑ u, B (u+d) (u+f)) = ∑ u, B u (u+(d-f)) := by
    simp_rw [hs (_+d) (_+f)]
    exact bond_translate B f d
  have dn : (∑ u, B (u+ -d) (u+ -f)) = ∑ u, B u (u+(d-f)) := by
    convert bond_translate B (-d) (-f) using 1
    simp [sub_eq_add_neg,add_comm]
  simp only [facePairs,Finset.sum_add_distrib,hs (_+f) _,hs (_+ -f) _,up,dn,rev,two_nsmul]
  abel

def triangularBondSum {x y : ℕ} [NeZero x] [NeZero y] (k : ℕ) (Jx Jy Jz : ℂ) :=
  let B := spinBond (A:=Cell x y) Jx Jy Jz k
  ∑ u : Cell x y, (B u (u+(1,0)) + B u (u+(0,1)) + B u (u+((1,0)-(0,1))))

/-- Face normalization gives one bilinear physical bond in each of the three
positive nearest-neighbour directions, even when a period is three. -/
theorem triangularH_bonds {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (hk : 0<k) (z : ℝ) :
    triangularH hx hy k z = triangularBondSum k (1+z) (1-z) (((z:ℂ)^2-1)/2) := by
  let B := spinBond (A:=Cell x y) (1+z) (1-z) (((z:ℂ)^2-1)/2) k
  let S (v : Cell x y × Bool) := B (triSites v 0) (triSites v 1) +
    B (triSites v 1) (triSites v 2) + B (triSites v 2) (triSites v 0)
  have hface (v : Cell x y × Bool) : (∑ p : Fin 3 → Fin k,
      liftFace (triangularConstituents hx hy (v,p)) (h z)) = k • S v :=
    constituent_face_bonds k (triangularFace hx hy v) _ _ _
  have H : (∑ v, S v) = 2 • triangularBondSum (x:=x) (y:=y) k (1+z) (1-z) (((z:ℂ)^2-1)/2) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    convert count_both_faces B (spinBond_comm _ _ _ k) (1,0) (0,1) using 1
    · apply Finset.sum_congr rfl
      rintro ⟨u,v⟩ _
      simp [S,triSites,facePairs,Matrix.cons_val,Prod.mk_add_mk,add_comm]
    · rfl
  unfold triangularH faceSum
  rw [Fintype.sum_prod_type]
  simp_rw [hface]
  rw [← Finset.smul_sum,H, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,smul_smul]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hcoeff : (1/(2*k):ℂ)*(k:ℂ)*(2:ℕ)=1 := by push_cast; field_simp
  rw [hcoeff,one_smul]

end Baxter.XYZ
