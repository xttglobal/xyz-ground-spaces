/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZHexagon
import Baxter.XYZExchange
import Baxter.XYZSpaces

noncomputable section
open Matrix
namespace Baxter.XYZ
namespace Hexagon

abbrev Site := Fin 6 × Bool
def epsilon (a b : Bool) : ℂ := if a=b then 0 else if a then -1 else 1

def covering (π : Equiv.Perm (Fin 6)) : Word Site → ℂ :=
  fun s => ∏ i, epsilon (s (π i,false)) (s (i,true))

def leftCover := covering (Equiv.refl (Fin 6))
def rightCover := covering (Equiv.addRight (1:Fin 6))
def defect := leftCover-rightCover

private def pairWords (π : Equiv.Perm (Fin 6)) : (Fin 6 → Bool × Bool) ≃ Word Site where
  toFun w j := if j.2 then (w j.1).2 else (w (π.symm j.1)).1
  invFun s i := (s (π i,false),s (i,true))
  left_inv w := by funext i; simp
  right_inv s := by funext j; rcases j with ⟨i,b⟩; cases b <;> simp

private theorem reindex_product (π : Equiv.Perm (Fin 6)) (u : Site → Spinor) (s : Word Site) :
    productVector u s = ∏ i,u (π i,false) (s (π i,false))*u (i,true) (s (i,true)) := by
  rw [productVector,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,Finset.prod_mul_distrib]
  rw [Equiv.prod_comp π (fun i => u (i,false) (s (i,false)))]
  ac_rfl

theorem covering_contraction (π : Equiv.Perm (Fin 6)) (u : Site → Spinor) :
    star (covering π) ⬝ᵥ productVector u = ∏ i, singlet (u (π i,false)) (u (i,true)) := by
  unfold dotProduct
  rw [← Equiv.sum_comp (pairWords π)]
  simp only [Pi.star_apply,covering,star_prod,reindex_product π,pairWords,Equiv.coe_fn_mk,
    Equiv.symm_apply_apply,Bool.false_eq_true,if_true,if_false,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool × Bool) =>
    star (epsilon b.1 b.2)*(u (π i,false) b.1*u (i,true) b.2))]
  apply Finset.prod_congr rfl
  intro i _
  simp [Fintype.sum_prod_type,epsilon,singlet]
  ring

/-- The local twelve-spin defect annihilates the tensor product for
every valid colouring of the six consecutively labelled triangles. -/
theorem defect_contraction (u : Fin 3 → Spinor) (c : Site → Fin 3)
    (hc : ∀ i, c (i,false) ≠ c (i+1,false))
    (hl : ∀ i, c (i,false) ≠ c (i,true))
    (hr : ∀ i, c (i+1,false) ≠ c (i,true)) :
    star defect ⬝ᵥ productVector (u ∘ c)=0 := by
  simp only [defect,star_sub,sub_dotProduct,leftCover,rightCover,covering_contraction]
  exact hexagon_defect_on_products u (fun i => c (i,false)) (fun i => c (i,true)) hc hl hr

private def ringTip : (Fin 6 → Bool) × (Fin 6 → Bool) ≃ Word Site :=
  ⟨fun w j => if j.2 then w.2 j.1 else w.1 j.1,fun s => (fun i => s (i,false),fun i => s (i,true)),
    fun _ => rfl,fun s => by funext j; rcases j with ⟨i,b⟩; cases b <;> rfl⟩

private theorem cover_overlap (π σ : Equiv.Perm (Fin 6)) :
    star (covering π) ⬝ᵥ covering σ =
      ∑ r : Fin 6 → Bool, if ∀ i,r (π i)=r (σ i) then 1 else 0 := by
  classical
  unfold dotProduct
  rw [← Equiv.sum_comp ringTip,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Pi.star_apply,covering,star_prod,ringTip,Equiv.coe_fn_mk,Bool.false_eq_true,if_true,if_false,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => star (epsilon (r (π i)) b)*epsilon (r (σ i)) b)]
  have hh (a b : Bool) : (∑ t, star (epsilon a t)*epsilon b t) = if a=b then 1 else 0 := by
    cases a <;> cases b <;> simp [epsilon]
  simp only [hh,Fintype.prod_boole]
  split_ifs <;> rfl

theorem norm_and_overlap : star leftCover ⬝ᵥ leftCover=64 ∧
    star rightCover ⬝ᵥ rightCover=64 ∧ star leftCover ⬝ᵥ rightCover=2 := by
  have hc : (Finset.univ.filter (fun r : Fin 6 → Bool => ∀ i,r i=r (i+1))).card=2 := by decide
  simp only [leftCover,rightCover,cover_overlap]
  constructor
  · simp
  constructor
  · simp
  · change (∑ r : Fin 6 → Bool, if ∀ i,r i=r (i+1) then (1:ℂ) else 0)=2
    rw [Finset.sum_boole,hc]; norm_num

theorem defect_ne_zero : defect≠0 := by
  intro hz
  have h : leftCover=rightCover := sub_eq_zero.mp hz
  have A := norm_and_overlap.1
  have B := norm_and_overlap.2.2
  rw [← h] at B
  rw [A] at B
  norm_num at B

end Hexagon
end Baxter.XYZ
