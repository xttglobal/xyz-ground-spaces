/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeProductGround
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Homogeneous physical symbols and the common-zero ideal of every
spectator slice of the kagome face equations. -/
noncomputable section
open MvPolynomial
namespace Baxter.XYZ

abbrev SpinRing (J : Type*) := MvPolynomial (J × Bool) ℂ

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Evaluate an ambient spin covector on the universal product state. -/
def spinSymbol (l : Module.Dual ℂ (Word J → ℂ)) : SpinRing J :=
  ∑ w : Word J, C (l ((Pi.basisFun ℂ (Word J)) w)) * ∏ e : J, X (e,w e)

theorem eval_spinSymbol (l : Module.Dual ℂ (Word J → ℂ)) (a : J × Bool → ℂ) :
    aeval a (spinSymbol l) = l (productVector (Function.curry a)) := by
  have h := congrArg l ((Pi.basisFun ℂ (Word J)).sum_repr (productVector (Function.curry a)))
  simpa [spinSymbol,productVector,Function.curry,Pi.basisFun_repr,mul_comm] using h

theorem homogeneous_spinSymbol (l : Module.Dual ℂ (Word J → ℂ)) :
    (spinSymbol l).IsHomogeneous (Fintype.card J) := by
  apply IsHomogeneous.sum
  intro w _
  apply IsHomogeneous.C_mul
  simpa using IsHomogeneous.prod Finset.univ (fun e : J => (X (e,w e) : SpinRing J))
    (fun _ => 1) (fun e _ => isHomogeneous_X ℂ (e,w e))

def spinSymbolLinear : Module.Dual ℂ (Word J → ℂ) →ₗ[ℂ] SpinRing J where
  toFun := spinSymbol
  map_add' l m := by simp [spinSymbol,add_mul,Finset.sum_add_distrib]
  map_smul' c l := by simp [spinSymbol,smul_eq_C_mul,Finset.mul_sum,mul_assoc]

theorem spinSymbol_injective : Function.Injective (spinSymbol (J:=J)) := by
  intro l m h
  apply (Pi.basisFun ℂ (Word J)).ext
  intro w
  let a (i : J × Bool) : ℂ := if w i.1=i.2 then 1 else 0
  have hw : productVector (Function.curry a) = (Pi.basisFun ℂ (Word J)) w := by
    funext v
    simp [productVector,Function.curry,a,Fintype.prod_boole,←funext_iff,Pi.single_apply,eq_comm]
  simpa only [eval_spinSymbol,hw] using congrArg (aeval a) h

omit [Fintype J] in
private theorem homogeneous_multiple {n : ℕ} {F : SpinRing J} (hF : F.IsHomogeneous n)
    (q : SpinRing J) : homogeneousComponent n (q*F) = coeff 0 q • F := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => simp [add_mul,hp,hq,add_smul]
  | monomial m c =>
    by_cases hm : m=0
    · subst m
      change homogeneousComponent n (C c*F) = coeff 0 (C c) • F
      simp [homogeneousComponent_eq_self hF,smul_eq_C_mul]
    · have hd : m.degree ≠ 0 := fun h => hm ((Finsupp.degree_eq_zero_iff m).mp h)
      rw [homogeneousComponent_of_mem ((isHomogeneous_monomial c rfl).mul hF)]
      simp [hd,coeff_monomial,hm]

/-- For homogeneous multilinear symbols, polynomial-ideal membership is
already membership in the original complex linear subspace of covectors. -/
theorem spinSymbol_mem_ideal (S : Submodule ℂ (Module.Dual ℂ (Word J → ℂ)))
    (l : Module.Dual ℂ (Word J → ℂ)) :
    spinSymbol l ∈ Ideal.span (spinSymbol '' (S : Set _)) ↔ l ∈ S := by
  let U := S.map spinSymbolLinear
  let d := Fintype.card J
  let T : Ideal (SpinRing J) := {
    carrier := {p | ∀ q, homogeneousComponent d (q*p) ∈ U}
    zero_mem' := fun _ => by simp
    add_mem' := fun ha hb q => by simpa [mul_add] using U.add_mem (ha q) (hb q)
    smul_mem' := fun r _ hp q => by simpa [smul_eq_mul,mul_assoc] using hp (q*r) }
  have hT : Ideal.span (spinSymbol '' (S : Set _)) ≤ T := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩ q
    rw [homogeneous_multiple (homogeneous_spinSymbol a)]
    exact U.smul_mem _ (Submodule.mem_map_of_mem ha)
  constructor
  · intro h
    have hU := hT h 1
    rw [one_mul,homogeneousComponent_eq_self (homogeneous_spinSymbol l)] at hU
    obtain ⟨a,ha,he⟩ := hU
    exact spinSymbol_injective he ▸ ha
  · intro hl
    exact Ideal.subset_span ⟨l,hl,rfl⟩

variable (x y : ℕ) [NeZero x] [NeZero y]

/-- The generators are the symbols of physical covectors with arbitrary
spectator polarisations. Every generator has degree one at every site. -/
def multilinearRowIdeal (z : ℝ) : Ideal (SpinRing (Edge x y)) :=
  Ideal.span (spinSymbol '' (physicalRows x y z false ⊔ physicalRows x y z true :
    Submodule ℂ (Covector x y)))

theorem multilinearRowIdeal_physical (z : ℝ) (l : Covector x y) :
    spinSymbol l ∈ multilinearRowIdeal x y z ↔ l ∈ (kagomeGround x y z).dualAnnihilator := by
  rw [kagomeGround_annihilator]
  exact spinSymbol_mem_ideal _ _

theorem multilinearRowIdeal_zeroLocus (z : ℝ) (a : Edge x y × Bool → ℂ) :
    a ∈ zeroLocus ℂ (multilinearRowIdeal x y z) ↔
      productVector (Function.curry a) ∈ kagomeGround x y z := by
  rw [multilinearRowIdeal,zeroLocus_span,← kagomeGround_annihilator]
  change (∀ p ∈ spinSymbol '' _, aeval a p = 0) ↔ _
  simp only [Set.forall_mem_image,eval_spinSymbol]
  exact Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _

/-- Hilbert's Nullstellensatz at the spin covectors. A multilinear
symbol vanishes on all proper-colouring components exactly when it lies in
the radical of the homogeneous physical row ideal. -/
theorem multilinearRowIdeal_radical (hx : 2 ≤ x) (hy : 2 ≤ y) (z : ℝ)
    (hz : 0 < z) (h1 : z < 1) (l : Covector x y) :
    spinSymbol l ∈ (multilinearRowIdeal x y z).radical ↔
      l ∈ (kagomePhaseSpan x y z).dualAnnihilator := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ),mem_vanishingIdeal_iff,
    Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    change kagomePhaseSpan x y z ≤ LinearMap.ker l
    apply Submodule.span_le.mpr
    rintro v ⟨c,b,hc,hb,rfl⟩
    let a (eb : Edge x y × Bool) := b (c eb.1) eb.2
    have hg := kagome_span_le_ground x y z
      (Submodule.subset_span (show productVector (b ∘ c) ∈
        {v | ∃ (d : Edge x y → Fin 3) (s : Fin 3 → Spinor),
          Proper d ∧ Phase z (s 0) (s 1) (s 2) ∧ v=productVector (s ∘ d)} from ⟨c,b,hc,hb,rfl⟩))
    exact (eval_spinSymbol l a).symm.trans (h a ((multilinearRowIdeal_zeroLocus x y z a).mpr hg))
  · intro h a ha
    rw [eval_spinSymbol]
    exact h _ (kagome_ground_product_mem_phaseSpan hx hy z hz h1 _
      ((multilinearRowIdeal_zeroLocus x y z a).mp ha))

end Baxter.XYZ
