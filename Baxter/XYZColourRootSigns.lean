/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootFactors
import Mathlib.Data.List.Perm.Basic

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

theorem erase_label_product {α : Type*} [DecidableEq α] {M : Type*} [CommMonoid M]
    {d : ℕ} (u : Fin d → α) (hu : Function.Injective u) (i : Fin d) (f : α → M) :
    (((List.ofFn u).erase (u i)).map f).prod=∏ j∈Finset.univ.erase i,f (u j) := by
  classical
  let xs := List.ofFn u
  have mem : u i∈xs := List.mem_ofFn.mpr ⟨i,rfl⟩
  have perm := List.perm_cons_erase mem
  have clean : u i∉xs.erase (u i) := (List.nodup_cons.mp (perm.nodup_iff.mp (List.nodup_ofFn.mpr hu))).1
  let g (x : α) := if x=u i then (1:M) else f x
  have same : (xs.erase (u i)).map f=(xs.erase (u i)).map g := by
    apply List.map_congr_left
    intro a ha
    change f a=(if a=u i then 1 else f a)
    exact (if_neg (fun h : a=u i => clean (h ▸ ha))).symm
  have he := (perm.map g).prod_eq
  simp only [List.map_cons,List.prod_cons,show g (u i)=1 from if_pos rfl,one_mul] at he
  rw [same,←he]
  simp only [xs,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  rw [←Finset.mul_prod_erase Finset.univ (fun j => g (u j)) (Finset.mem_univ i),show g (u i)=1 from if_pos rfl,one_mul]
  exact Finset.prod_congr rfl fun j hj => if_neg (fun h => (Finset.mem_erase.mp hj).1 (hu h))

private theorem prod_neg {I : Type*} (T : Finset I) (g : I → ℂ) :
    (∏ j∈T,-g j)=(-1:ℂ)^T.card*(∏ j∈T,g j) := by
  calc
    _ = ∏ j∈T,(-1:ℂ)*g j := Finset.prod_congr rfl fun _ _ => (neg_one_mul _).symm
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]

private theorem neg_inv_except {d : ℕ} (i : Fin d) (he : Even d) (g : Fin d → ℂ) (hi : g i=1) :
    (∏ j∈Finset.univ.erase i,-(g j)⁻¹)= -(∏ j,g j)⁻¹ := by
  have hodd : Odd (d-1) := by
    obtain ⟨a,ha⟩ := he
    have hd := i.isLt
    exact ⟨a-1,by omega⟩
  have same := Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)
  rw [hi,one_mul] at same
  rw [prod_neg,Finset.prod_inv_distrib,same,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,hodd.neg_one_pow,neg_one_mul]

private theorem neg_inv_full {d : ℕ} (he : Even d) (g : Fin d → ℂ) :
    (∏ j,-(g j)⁻¹)=(∏ j,g j)⁻¹ := by
  rw [prod_neg,Finset.prod_inv_distrib,Finset.card_univ,Fintype.card_fin,he.neg_one_pow,one_mul]

private theorem scattering_diag {r : ℝ} (h1 : r<1) (t : ℝ) :
    scattering r (circleValue t/circleValue t)=1 := by
  have nz : circleValue t≠0 := Complex.exp_ne_zero _
  rw [div_self nz,scattering,mul_one]
  exact div_self (show 1-(r:ℂ)≠0 by exact_mod_cast (sub_pos.mpr h1).ne')

theorem even_root_scattering {n : ℕ} {r : ℝ} (hr : 0<r) (h1 : r<1) {w : Roots (2*n)}
    (eqs : RealRootEquations r w) :
    let m := 2*n
    let X := fun i => circleValue (w.1 i)
    let Y := fun i => circleValue (w.2 i)
    (∀ i,(-scattering r (X i))^(3*m)*(∏ j∈Finset.univ.erase i,-(scattering (r^2) (X i/X j))⁻¹)=
      ∏ j,-(scattering r (X i/Y j))⁻¹) ∧
    (∀ i,(∏ j,-scattering r (Y i/X j))*(∏ j∈Finset.univ.erase i,-(scattering (r^2) (Y i/Y j))⁻¹)=1) := by
  let m := 2*n
  have evenM : Even m := ⟨n,by dsimp [m]; omega⟩
  have evenX : Even (2*m) := ⟨m,by omega⟩
  have evenN : Even (3*m) := ⟨3*n,by dsimp [m]; omega⟩
  have s1 := pow_lt_one₀ hr.le h1 (by decide : 2≠0)
  have ⟨A,B⟩ := rational_root_equations hr.le h1 eqs
  dsimp only
  constructor
  · intro i
    have val := A i
    rw [evenN.neg_pow,neg_inv_except i evenX _ (scattering_diag s1 _),neg_inv_full evenM]
    have nz : (∏ j,scattering r (circleValue (w.1 i)/circleValue (w.2 j)))≠0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => scattering_ne_zero hr.le h1 (by rw [norm_div,circle_norm,circle_norm,div_one])
    apply (mul_eq_one_iff_eq_inv₀ nz).mp
    rw [div_eq_mul_inv] at val
    linear_combination -val
  · intro i
    have val := B i
    rw [prod_neg,Finset.card_univ,Fintype.card_fin,evenX.neg_one_pow,one_mul,
      neg_inv_except i evenM _ (scattering_diag s1 _)]
    have minus : (-1:ℂ)^(2*n+1)= -1 := by rw [pow_succ (-1:ℂ) (2*n),evenM.neg_one_pow,one_mul]
    rw [minus,div_eq_mul_inv] at val
    linear_combination -val

end Baxter.XYZ.Honeycomb.Bethe

