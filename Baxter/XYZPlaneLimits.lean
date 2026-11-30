/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPhaseAverages
import Baxter.XYZPlaneTori
import Baxter.XYZCylinderProducts
import Baxter.XYZTriangularFinite

noncomputable section
open Matrix MeasureTheory Filter
open scoped Topology ComplexOrder Classical
namespace Baxter.XYZ

/-- Finite periodic density matrices supported on the physical ground space. -/
structure TorusGroundDensity {x y : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y) (k : ℕ) (z : ℝ) where
  matrix : Matrix (Word (Cell x y × Fin k)) (Word (Cell x y × Fin k)) ℂ
  positive : matrix.PosSemidef
  normalized : matrix.trace=1
  columns : ∀ t,(fun s => matrix s t)∈triangularGround hx hy k z

def mixedTorusDensity {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y) (hk : 0<k) (z : ℝ)
    (μ : ProbabilityMeasure ConditionalTriple) (hμ : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val) :
    TorusGroundDensity hx hy k z where
  matrix := phaseAverage μ (triClass hx hy k)
  positive := phaseAverage_positive z μ hμ (triClass hx hy k)
  normalized := phaseAverage_trace z μ hμ (triClass hx hy k)
  columns t := by
    apply phaseAverage_column μ (triClass hx hy k) t
    filter_upwards [hμ] with D hD
    obtain ⟨v,hv,hp⟩ := hD
    let a := v ∘ triClass hx hy k
    have eq : phaseTensor (triClass hx hy k) D=vecMulVec (productVector a) (star (productVector a)) := by
      rw [← tensor_projection]
      exact congrArg siteTensor (funext fun i => (hv _).2)
    have h : (fun s => phaseTensor (triClass hx hy k) D s t)=star (productVector a t) • productVector a := by
      rw [eq]; funext s; exact mul_comm _ _
    rw [h]
    exact (triangularGround hx hy k z).smul_mem _ (triangular_span_le_ground hx hy hk z
      (Submodule.subset_span ⟨v,hp,rfl⟩))

/-- Reduce a finite plane cylinder modulo both periods, then take its ordinary
partial trace. The zero branch applies only before the cylinder embeds. -/
def torusMarginal {I : Type} [Fintype I] [DecidableEq I] {x y k : ℕ} [NeZero x] [NeZero y]
    {hx : 3∣x} {hy : 3∣y} {z : ℝ} (D : TorusGroundDensity hx hy k z) (f : I ↪ (Plane × Fin k)) :
    Matrix (Word I) (Word I) ℂ := by
  classical
  exact if h : Function.Injective (reduceSpin x y ∘ f) then partialDensity ⟨_,h⟩ D.matrix else 0

/-- For any phase probability measure its periodic ground states have
eventually identical local density matrices on each fixed plane cylinder. -/
theorem mixed_periodic_limit {k : ℕ} (hk : 0<k) (z : ℝ) (μ : ProbabilityMeasure ConditionalTriple)
    (hμ : ∀ᵐ D ∂(μ : Measure ConditionalTriple), IsPhaseDensity z D.val) (x y : ℕ → ℕ)
    [∀ n,NeZero (x n)] [∀ n,NeZero (y n)] (dx : ∀ n,3∣x n) (dy : ∀ n,3∣y n)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ (Plane × Fin k)) :
    ∀ᶠ n in atTop, torusMarginal (mixedTorusDensity (dx n) (dy n) hk z μ hμ) f =
        (mixedSpinState z μ hμ (fun j : Plane × Fin k => planeColour j.1)).density f := by
  classical
  filter_upwards [eventually_periodic_embedding f x y hx hy] with n hn
  simp only [torusMarginal,dif_pos hn,mixedTorusDensity,phaseAverage_partial _ z μ hμ]
  apply congrArg (phaseAverage μ)
  exact funext fun i => reduce_colour (dx n) (dy n) (f i).1

private theorem same_sum {α : Type*} (f : α → ℂ) (a b : Fintype α) :
    (@Finset.univ α a).sum f=(@Finset.univ α b).sum f := by
  cases Subsingleton.elim a b
  rfl

private theorem split_product_scalar {I J : Type*} [Fintype I] [Fintype J] (g : I ↪ J)
    (a : J → Spinor) (w : Word {j // j∉Set.range g}) :
    ∃ d : ℂ,(fun s => productVector a ((wordSplit g).symm (s,w)))=d • productVector (a ∘ g) := by
  refine ⟨∏ j : {j // j∉Set.range g},a j.val (w j),?_⟩
  funext s
  rw [product_split g,Equiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

private theorem partial_column {I J : Type*} [Fintype I] [Fintype J] (g : I ↪ J)
    (D : Matrix (Word J) (Word J) ℂ) (t : Word I) (K : Submodule ℂ (Word I → ℂ))
    (H : ∀ w : Word {j // j∉Set.range g},
      (fun s => D ((wordSplit g).symm (s,w)) ((wordSplit g).symm (t,w)))∈K) :
    (fun s => partialDensity g D s t)∈K := by
  let col (w : Word {j // j∉Set.range g}) (s : Word I) :=
    D ((wordSplit g).symm (s,w)) ((wordSplit g).symm (t,w))
  have eq : (fun s => partialDensity g D s t)=∑ w,col w := by
    funext s
    simp only [partialDensity,spectatorSum,Matrix.of_apply,Finset.sum_apply,col]
    exact same_sum (fun w => D ((wordSplit g).symm (s,w)) ((wordSplit g).symm (t,w))) _ _
  rw [eq]
  exact K.sum_mem (fun w _ => H w)

private theorem slice_ground {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y)
    (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1) (R : Finset Plane)
    (g : (R × Fin k) ↪ (Cell x y × Fin k)) (hg : ∀ i, triClass hx hy k (g i)=planeColour i.1.val)
    (w : Word {j // j∉Set.range g}) {v : Word (Cell x y × Fin k) → ℂ}
    (hv : v∈triangularGround hx hy k z) :
    (fun s => v ((wordSplit g).symm (s,w)))∈planeLocalSpace R z := by
  rw [(triangular_finite x y hx hy k hk z hz hz').1] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u,hp,rfl⟩ := hv
    let a := u ∘ triClass hx hy k
    obtain ⟨d,eq⟩ := split_product_scalar g a w
    have he : (a ∘ g)=(fun j : R × Fin k => u (planeColour j.1.val)) := funext fun j => congrArg u (hg j)
    rw [show (u ∘ triColour hx hy ∘ Prod.fst)=a from rfl,eq,he]
    exact (planeLocalSpace R z).smul_mem _ (planeLocal_product R z u hp)
  | zero => exact (planeLocalSpace R z).zero_mem
  | add a b _ _ ha hb => exact (planeLocalSpace R z).add_mem ha hb
  | smul r a _ ha => exact (planeLocalSpace R z).smul_mem r ha

theorem torusMarginal_local {x y k : ℕ} [NeZero x] [NeZero y] (dx : 3∣x) (dy : 3∣y)
    (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1) (D : TorusGroundDensity dx dy k z) (R : Finset Plane) (t) :
    (fun s => torusMarginal D (patchSites R k) s t)∈planeLocalSpace R z := by
  classical
  unfold torusMarginal
  split
  next hi =>
    let g : (R × Fin k) ↪ (Cell x y × Fin k) := ⟨_,hi⟩
    apply partial_column g D.matrix t
    intro w
    exact slice_ground dx dy hk z hz hz' R g (fun j => reduce_colour dx dy j.1.val) w (D.columns _)
  next _ => exact (planeLocalSpace R z).zero_mem

/-- Any local limit of periodic triangular ground densities is frustration-free. -/
theorem periodic_limits_frustrationFree {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (x y : ℕ → ℕ) [∀ n,NeZero (x n)] [∀ n,NeZero (y n)] (dx : ∀ n,3∣x n) (dy : ∀ n,3∣y n)
    (D : ∀ n,TorusGroundDensity (dx n) (dy n) k z) (ω : InfiniteSpinState (Plane × Fin k))
    (hlim : ∀ R : Finset Plane, ∀ s t,Tendsto (fun n => torusMarginal (D n) (patchSites R k) s t)
      atTop (𝓝 (ω.density (patchSites R k) s t))) : InfiniteFrustrationFree ω z := by
  intro R t
  apply (mem_planeLocalSpace R z _).mp
  exact (planeLocalSpace (k:=k) R z).closed_of_finiteDimensional.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun s => hlim R s t)
    (Eventually.of_forall fun n => torusMarginal_local (dx n) (dy n) hk z hz hz' (D n) R t)

end Baxter.XYZ
