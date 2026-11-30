/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeJacobian
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Projection

/-! Exterior powers and the common relation fibres on each colouring component. -/
noncomputable section
open scoped TensorProduct
namespace Baxter.XYZ

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def exteriorSubspace (n : ℕ) (P : Submodule ℂ V) :=
  LinearMap.range (exteriorPower.map n P.subtype)

private theorem exterior_mono (n : ℕ) {P Q : Submodule ℂ V} (h : P ≤ Q) :
    exteriorSubspace n P ≤ exteriorSubspace n Q := by
  rintro _ ⟨v,rfl⟩
  refine ⟨exteriorPower.map n (Submodule.inclusion h) v,?_⟩
  rw [← LinearMap.comp_apply,← exteriorPower.map_comp]
  rfl

/-- Intersecting the exterior images of two subspaces commutes with taking
their exterior power, without a decomposability hypothesis. -/
theorem exterior_inf (n : ℕ) (P Q : Submodule ℂ V) :
    exteriorSubspace n (P ⊓ Q) = exteriorSubspace n P ⊓ exteriorSubspace n Q := by
  apply le_antisymm (le_inf (exterior_mono _ inf_le_left) (exterior_mono _ inf_le_right))
  intro v hv
  obtain ⟨S,hd,hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : P ⊓ Q ≤ Q)
  have hSQ : S ≤ Q := hs ▸ le_sup_right
  have hPS : Disjoint P S := by
    rw [Submodule.disjoint_def] at hd ⊢
    exact fun w hp hS => hd w ⟨hp,hSQ hS⟩ hS
  obtain ⟨R,hPR,hRS⟩ := hPS.exists_isCompl
  let π := R.projection S hRS
  have hP (w : V) (hp : w ∈ P) : π w = w := R.projection_apply_of_mem_left hRS (hPR hp)
  have hQ (w : Q) : π w.val ∈ P ⊓ Q := by
    have hw : w.val ∈ (P ⊓ Q) ⊔ S := hs.symm ▸ w.property
    rw [Submodule.mem_sup] at hw
    obtain ⟨a,ha,b,hb,he⟩ := hw
    rw [←he,map_add,hP a ha.1,R.projection_apply_of_mem_right hRS hb,add_zero]
    exact ha
  let φ : Q →ₗ[ℂ] ↥(P ⊓ Q) := (π.comp Q.subtype).codRestrict _ hQ
  have hf : π.comp P.subtype = P.subtype := LinearMap.ext (fun x => hP _ x.property)
  obtain ⟨p,hp⟩ := hv.1
  obtain ⟨q,hq⟩ := hv.2
  have hfix : exteriorPower.map n π v = v := by
    rw [← hp,← LinearMap.comp_apply,← exteriorPower.map_comp,hf]
  refine ⟨exteriorPower.map n φ q,?_⟩
  calc
    _ = exteriorPower.map n π (exteriorPower.map n Q.subtype q) := by
      rw [← LinearMap.comp_apply,← exteriorPower.map_comp,← LinearMap.comp_apply,← exteriorPower.map_comp]
      rfl
    _ = _ := hq ▸ hfix

private theorem exterior_top (n : ℕ) : exteriorSubspace n (⊤ : Submodule ℂ V) = ⊤ :=
  LinearMap.range_eq_top.mpr (exteriorPower.map_surjective (fun x => ⟨⟨x,trivial⟩,rfl⟩))

theorem exterior_finset_inf {ι : Type*} (n : ℕ) (S : Finset ι) (P : ι → Submodule ℂ V) :
    exteriorSubspace n (S.inf P) = S.inf (fun i => exteriorSubspace n (P i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [exterior_top]
  | insert i S hi ih => simp [exterior_inf,ih]

def colourJacobianFunctional {x y : ℕ} (z : ℝ) (c : Edge x y → Fin 3) (u : Cell x y)
    (p : Equiv.Perm (Fin 3)) : (Cell x y → RowPair) →ₗ[ℂ] ℂ where
  toFun l := ∑ j, pairContract (l (whiteEnd (u,j))) (testColumns z (Real.sqrt z) (p (c (u,j))))
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [pairContract]
    ring
  map_smul' r v := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [pairContract]
    ring

/-- The m-fold exterior images of the six Jacobian relation fibres
have zero intersection for every colouring of every supported torus. -/
theorem kagome_jacobian_exterior_vanish {x y : ℕ} [NeZero x] [NeZero y] (hx : 2 ≤ x) (hy : 2 ≤ y)
    (z : ℝ) (hz : 0<z) (hz' : z<1) (c : Edge x y → Fin 3) (hc : Proper c) :
    Finset.univ.inf (fun p : Equiv.Perm (Fin 3) =>
      exteriorSubspace (x*y) (⨅ u : Cell x y, LinearMap.ker (colourJacobianFunctional z c u p))) = ⊥ := by
  classical
  let R (p : Equiv.Perm (Fin 3)) := ⨅ u : Cell x y, LinearMap.ker (colourJacobianFunctional z c u p)
  let T := Finset.univ.inf R
  change Finset.univ.inf (fun p => exteriorSubspace (x*y) (R p)) = ⊥
  rw [← exterior_finset_inf]
  change exteriorSubspace (x*y) T = ⊥
  have const (l : T) (u : Cell x y) : l.val u = l.val (0,0) := by
    apply (kagome_common_jacobian_relations z hz hz' c hc l.val).mp _ u
    intro w p
    have hp : T ≤ R p := Finset.inf_le (Finset.mem_univ p)
    exact ((Submodule.mem_iInf _).mp (hp l.property) w)
  let eval : T →ₗ[ℂ] RowPair := (LinearMap.proj (0,0)).comp T.subtype
  have hinj : Function.Injective eval := by
    intro l k he
    apply Subtype.ext
    funext u
    exact (const l u).trans (he.trans (const k u).symm)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  have hm : Module.finrank ℂ T < x*y := by
    have hxy := Nat.mul_le_mul hx hy
    have hpair : Module.finrank ℂ RowPair = 2 := by simp [RowPair,Module.finrank_prod]
    omega
  have hzero : Module.finrank ℂ (⋀[ℂ]^(x*y) T) = 0 := by
    rw [exteriorPower.finrank_eq,Nat.choose_eq_zero_of_lt hm]
  haveI : Subsingleton (⋀[ℂ]^(x*y) T) := Module.finrank_zero_iff.mp hzero
  apply le_antisymm _ bot_le
  rintro _ ⟨w,rfl⟩
  rw [Subsingleton.elim w 0,map_zero]
  exact Submodule.zero_mem _

end Baxter.XYZ
