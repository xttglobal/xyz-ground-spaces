/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZHexagonOpen
import Baxter.XYZCylinderExpectation
import Baxter.XYZCylinderProducts

noncomputable section
open Matrix
open scoped ComplexOrder Classical Topology
namespace Baxter.XYZ.Hexagon

theorem defect_mass : star defect ⬝ᵥ defect=124 := by
  have rev : star rightCover ⬝ᵥ leftCover=2 := by
    rw [star_dotProduct rightCover leftCover,norm_and_overlap.2.2,star_ofNat]
  simp only [defect,star_sub,sub_dotProduct,dotProduct_sub,norm_and_overlap.1,norm_and_overlap.2.1,
    norm_and_overlap.2.2,rev]
  norm_num

def defectProjector := (1/124:ℂ) • vecMulVec defect (star defect)

theorem defectProjector_orthogonal : defectProjector.PosSemidef ∧ defectProjector*defectProjector=defectProjector := by
  constructor
  · exact (posSemidef_vecMulVec_self_star _).smul (by
      simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
        Complex.zero_le_real.mpr (show (0:ℝ) ≤ 1/124 by norm_num))
  · simp only [defectProjector,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,
      defect_mass,vecMulVec_smul,smul_smul]
    norm_num

/-- The six indicated triples occur as faces in the physical honeycomb torus.
The injection requires twelve distinct sites. -/
def PeriodicHexagon {x y : ℕ} (f : Site ↪ Edge x y) := ∀ i : Fin 6,
  ∃ (v : Cell x y × Bool) (p : Equiv.Perm (Fin 3)), ∀ j, f (rimFace i j)=honeycombFace v (p j)

private theorem valid_colours {x y : ℕ} (f : Site ↪ Edge x y) (hf : PeriodicHexagon f)
    (c : Colouring x y) (i : Fin 6) : Function.Injective (c.val ∘ f ∘ rimFace i) := by
  obtain ⟨v,p,h⟩ := hf i
  intro j k he
  change c.val (f (rimFace i j))=c.val (f (rimFace i k)) at he
  rw [h,h] at he
  exact p.injective (c.property v he)

private theorem lift_annihilates {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ↪ J)
    (M : Matrix (Word I) (Word I) ℂ) (u : J → Spinor) (h : M *ᵥ productVector (u ∘ e)=0) :
    liftCylinder e M *ᵥ productVector u=0 := by
  classical
  funext s
  rw [liftCylinder,submatrix_mulVec_equiv]
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,Fintype.sum_prod_type,
    Matrix.one_apply,mul_ite,mul_zero,mul_one,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [product_split e u,Equiv.apply_symm_apply]
  simp only [← mul_assoc,← Finset.sum_mul]
  change (M *ᵥ productVector (u ∘ e)) _ * _=0
  rw [h,Pi.zero_apply,zero_mul]

private theorem proper_contraction (a : Fin 3 → Spinor) (c : Site → Fin 3)
    (hc : ∀ i, Function.Injective (c ∘ rimFace i)) : star defect ⬝ᵥ productVector (a ∘ c)=0 :=
  defect_contraction a c (fun i => (hc i).ne (by decide : (0:Fin 3)≠1))
    (fun i => (hc i).ne (by decide : (0:Fin 3)≠2)) (fun i => (hc i).ne (by decide : (1:Fin 3)≠2))

private theorem defectProjector_annihilates {w : Word Site → ℂ} (hw : star defect ⬝ᵥ w=0) :
    defectProjector *ᵥ w=0 := by
  rw [defectProjector,smul_mulVec,vecMulVec_mulVec,hw,MulOpposite.op_zero,zero_smul,smul_zero]

/-- The vanishing singlet contraction holds for arbitrary three spinors and
every proper colouring of the embedded patch. -/
theorem projector_kills_colouring {x y : ℕ} [NeZero x] [NeZero y] (f : Site ↪ Edge x y)
    (hf : PeriodicHexagon f) (c : Colouring x y) (a : Fin 3 → Spinor) :
    liftCylinder f defectProjector *ᵥ productVector (a ∘ c.val)=0 :=
  lift_annihilates f defectProjector _ (defectProjector_annihilates
    (proper_contraction a (c.val ∘ f) (valid_colours f hf c)))

/-- The local projector kills every state in the common-phase span. -/
theorem projector_kills_span {x y : ℕ} [NeZero x] [NeZero y] (f : Site ↪ Edge x y)
    (hf : PeriodicHexagon f) (z : ℝ) {v} (hv : v ∈ kagomePhaseSpan x y z) :
    liftCylinder f defectProjector *ᵥ v=0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨c,a,hc,_,rfl⟩ := h
    exact projector_kills_colouring f hf ⟨c,hc⟩ a
  | zero => exact mulVec_zero _
  | add a b _ _ ha hb => rw [mulVec_add,ha,hb,zero_add]
  | smul t v _ h => rw [mulVec_smul,h,smul_zero]

theorem zero_defect_marginal {x y : ℕ} [NeZero x] [NeZero y] (f : Site ↪ Edge x y)
    (hf : PeriodicHexagon f) (z : ℝ) (D : Matrix (Word (Edge x y)) (Word (Edge x y)) ℂ)
    (hD : ∀ t,(fun s => D s t) ∈ kagomePhaseSpan x y z) :
    localExpectation (partialDensity f D) defectProjector=0 := by
  rw [partialDensity_dual,expectation_apply,Matrix.trace_mul_comm]
  have h : liftCylinder f defectProjector * D=0 := by
    ext s t
    exact congrFun (projector_kills_span f hf z (hD t)) s
  rw [h,Matrix.trace_zero]

/-- A local limit retains zero defect weight on the embedded hexagon. -/
theorem zero_defect_limit (x y : ℕ → ℕ) [∀ n, NeZero (x n)] [∀ n, NeZero (y n)]
    (f : ∀ n, Site ↪ Edge (x n) (y n)) (hf : ∀ n, PeriodicHexagon (f n))
    (z : ℝ) (D : ∀ n, Matrix (Word (Edge (x n) (y n))) (Word (Edge (x n) (y n))) ℂ)
    (hD : ∀ n t, (fun s => D n s t) ∈ kagomePhaseSpan (x n) (y n) z)
    (ρ : Matrix (Word Site) (Word Site) ℂ)
    (hρ : ∀ s t, Filter.Tendsto (fun n => partialDensity (f n) (D n) s t)
      Filter.atTop (𝓝 (ρ s t))) : localExpectation ρ defectProjector = 0 := by
  let e := fun n => localExpectation (partialDensity (f n) (D n)) defectProjector
  have he : Filter.Tendsto e Filter.atTop (𝓝 (localExpectation ρ defectProjector)) := by
    simp only [e, expectation_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ =>
      (hρ s t).mul_const _
  exact tendsto_nhds_unique_of_eventuallyEq he tendsto_const_nhds
    (Filter.Eventually.of_forall fun n => zero_defect_marginal (f n) (hf n) z (D n) (hD n))

end Baxter.XYZ.Hexagon
