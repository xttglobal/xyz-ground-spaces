/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlaneDensity
import Baxter.XYZPlaneRows
import Baxter.XYZPureQubit
import Baxter.XYZConditionalTopology

noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace Baxter.XYZ

private theorem integrable_cont {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : FrequencySpace → V} (hg : Continuous g) (μ : ProbabilityMeasure FrequencySpace) :
    Integrable g (μ : Measure _) := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def sameColourFour {k : ℕ} (hk : 0<k) (c : Fin 3) : Fin 4 ↪ (Plane × Fin k) :=
  (show Fin 4 ↪ (Fin 4 × Fin 3) from ⟨fun i => (i,c),fun _ _ h => congrArg Prod.fst h⟩).trans
    (referenceCells k hk 4)

/-- A two-by-two minor times its complex conjugate is tested on four distinct
constituents of the same colour. Their one-sided swap symmetry gives zero norm. -/
theorem plane_conditionals_pure {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (ω : InfiniteSpinState (Plane × Fin k)) (hω : InfiniteFrustrationFree ω z)
    (μ : ProbabilityMeasure FrequencySpace)
    (rep : ∀ n (f : Fin n ↪ (Plane × Fin k)) (s t : Word (Fin n)),
      ω.density f s t = ∫ p : FrequencySpace, ∏ i, conditionalSpin p (planeColour (f i).1) (s i) (t i)
        ∂(μ : Measure _)) :
    ∀ᵐ p ∂(μ : Measure _), ∀ c, (conditionalSpin p c)*(conditionalSpin p c)=conditionalSpin p c ∧
      (conditionalSpin p c).PosSemidef := by
  apply ae_all_iff.mpr
  intro c
  let f := sameColourFour hk c
  have fc (i : Fin 4) : planeColour (f i).1=c := reference_colour hk (i,c)
  let D (p : FrequencySpace) := conditionalSpin p c
  let A (p : FrequencySpace) := D p false false*D p true true
  let B (p : FrequencySpace) := D p true false*D p false true
  have ca : Continuous A := (conditional_continuous c false false).mul (conditional_continuous c true true)
  have cb : Continuous B := (conditional_continuous c true false).mul (conditional_continuous c false true)
  let s : Fin 4 → Bool := ![false,true,false,true]
  let v : Fin 4 → Bool := ![false,true,true,false]
  have row (t) := plane_density_rows hk z hz hz' ω hω f 0 1 ((fc _).trans (fc _).symm) s t
  have H (t) := (rep 4 f s t).symm.trans ((row t).trans (rep 4 f (s ∘ Equiv.swap 0 1) t))
  have ha : (∫ p, A p*A p ∂(μ : Measure _))=∫ p, B p*A p ∂(μ : Measure _) := by
    simpa [fc,s,A,B,D,Fin.prod_univ_succ,Equiv.swap_apply_def,mul_assoc] using H s
  have hb : (∫ p, A p*B p ∂(μ : Measure _))=∫ p, B p*B p ∂(μ : Measure _) := by
    simpa [fc,s,v,A,B,D,Fin.prod_univ_succ,Equiv.swap_apply_def,mul_assoc,mul_comm,mul_left_comm] using H v
  have hr (p : FrequencySpace) : star (A p-B p)=A p-B p := by
    have hh : (D p).IsHermitian := reconstructed_hermitian (colourMarginal p c)
    simp only [A,B,star_sub,star_mul']
    change star (D p false false)*star (D p true true)-
      star (D p true false)*star (D p false true)=_
    simp only [hh.apply]
    ring
  have sq (p : FrequencySpace) : (Complex.normSq (A p-B p):ℂ)=
      (A p*A p-B p*A p)-(A p*B p-B p*B p) := by
    rw [Complex.normSq_eq_conj_mul_self]
    change star (A p-B p)*(A p-B p)=_
    rw [hr]; ring
  have zeroInt : (∫ p, Complex.normSq (A p-B p) ∂(μ : Measure _))=0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal (μ:=(μ : Measure _)) (f:=fun p => Complex.normSq (A p-B p))]
    simp_rw [sq]
    rw [integral_sub,integral_sub,integral_sub,ha,hb]
    · simp
    all_goals apply integrable_cont _ μ
    all_goals first | exact (ca.mul ca).sub (cb.mul ca) | exact (ca.mul cb).sub (cb.mul cb) |
      exact ca.mul ca | exact cb.mul ca | exact ca.mul cb | exact cb.mul cb
  have hz0 := (integral_eq_zero_iff_of_nonneg (fun p => Complex.normSq_nonneg (A p-B p))
    (integrable_cont ((Complex.continuous_normSq).comp (ca.sub cb)) μ)).mp zeroInt
  filter_upwards [hz0] with p hp
  have hd : A p=B p := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hp)
  have ht := reconstructed_trace (colourMarginal p c)
  apply qubit_projection_of_swap _ (reconstructed_hermitian _) ht
  change ((D p)*(D p)).trace=1
  change (D p).trace=1 at ht
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_bool,Matrix.mul_apply] at ht ⊢
  dsimp [A,B] at hd
  linear_combination (D p false false + D p true true+1)*ht-2*hd

end Baxter.XYZ
