/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZLocalPhaseDensity
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Baxter.XYZ

private theorem expectation_zero_product {V : Type*} [Fintype V] [DecidableEq V]
    (D M : Matrix V V ℂ) (hd : D.PosSemidef) (hm : M.PosSemidef)
    (he : localExpectation D M=0) : M*D=0 := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.nonneg
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  rw [Matrix.star_eq_conjTranspose] at hA hB
  have q : ((A*Bᴴ)ᴴ*(A*Bᴴ)).trace=0 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc, Matrix.mul_assoc (Bᴴ*B) Aᴴ A,← hA,← hB,Matrix.trace_mul_comm]
    exact he
  have t := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp q
  have t' : B*Aᴴ=0 := by simpa using congrArg Matrix.conjTranspose t
  rw [hA,hB,← Matrix.mul_assoc,Matrix.mul_assoc Bᴴ B Aᴴ,t',mul_zero,zero_mul]

def planeTranslation (k : ℕ) (u : Plane) : Equiv.Perm (Plane × Fin k) :=
  (Equiv.addLeft u).prodCongr (Equiv.refl _)

def TranslationInvariant {k : ℕ} (ω : InfiniteSpinState (Plane × Fin k)) :=
  ∀ u : Plane, ∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ (Plane × Fin k)),
    ω.density (f.trans (planeTranslation k u).toEmbedding)=ω.density f

/-- Physical spin-k/2 states have symmetric support on the k constituents
of each individual lattice site. -/
def PhysicalPlaneState {k : ℕ} (ω : InfiniteSpinState (Plane × Fin k)) :=
  ∀ (R : Finset Plane) t,OnsiteSymmetric (fun s => ω.density (patchSites R k) s t)

private def planeFace {k : ℕ} (q : Plane × Bool) (p : Fin 3 → Fin k) :=
  constituentFace (triangularFace (x:=0) (y:=0) (dvd_zero _) (dvd_zero _) q) p

private def planeFaceEnergy {k : ℕ} (z : ℝ) (ω : InfiniteSpinState (Plane × Fin k)) (q : Plane × Bool)
    (p : Fin 3 → Fin k) := localExpectation (ω.density (planeFace q p)) (faceWordExcess z)

private theorem localFace_nonneg {k : ℕ} (z : ℝ) (ω : InfiniteSpinState (Plane × Fin k))
    (q : Plane × Bool) (p : Fin 3 → Fin k) : 0≤planeFaceEnergy z ω q p :=
  expectation_nonneg (ω.positive _) ((physical_posSemidef z).submatrix _)

/-- Shifted energy per site, including both elementary triangle orientations
and the constituent-pair normalization used for the periodic Hamiltonian. -/
def planeEnergyExcess {k : ℕ} (z : ℝ) (ω : InfiniteSpinState (Plane × Fin k)) : ℝ :=
  (1/(2*k)) * ∑ t : Bool × (Fin 3 → Fin k),(planeFaceEnergy z ω (0,t.1) t.2).re

theorem planeEnergyExcess_nonneg {k : ℕ} (z : ℝ) (ω : InfiniteSpinState (Plane × Fin k)) :
    0≤planeEnergyExcess z ω :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => (Complex.nonneg_iff.mp (localFace_nonneg _ _ _ _)).1)

private theorem translated_face {k : ℕ} (q : Plane × Bool) (p : Fin 3 → Fin k) :
    (planeFace (0,q.2) p).trans (planeTranslation k q.1).toEmbedding=planeFace q p := by
  apply Function.Embedding.ext
  intro i
  refine Prod.ext ?_ (by rfl)
  change q.1+triSites ((0:Plane),q.2) i=triSites q i
  rcases q with ⟨⟨x,y⟩,b⟩
  cases b <;> fin_cases i <;> simp [triSites]

private theorem word_lift_face {I : Type*} [Fintype I] [DecidableEq I] (f : Face I) (z : ℝ) :
    liftCylinder f (faceWordExcess z)=liftFace f (h z-e z • 1) := lift_face_excess f z

private theorem face_energy_zero_of_ff {k : ℕ} (z : ℝ) (ω : InfiniteSpinState (Plane × Fin k))
    (hω : InfiniteFrustrationFree ω z) (q : Plane × Bool) (p : Fin 3 → Fin k) : planeFaceEnergy z ω q p=0 := by
  classical
  let f := planeFace q p
  let R := Finset.univ.image (fun i => (f i).1)
  have hi (i) : (f i).1∈R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let g : Face (R × Fin k) := ⟨fun i => (⟨_,hi i⟩,(f i).2),
    fun _ _ he => f.injective (congrArg (patchSites R k) he)⟩
  let D := ω.density (patchSites R k)
  have marginal : ω.density f=partialDensity g D := ω.consistent (patchSites R k) g
  have kill : liftFace g (h z-e z • 1)*D=0 := by
    ext s t
    exact congrFun ((hω R t).2 g ⟨q,Equiv.refl _,fun _ => rfl⟩) s
  change localExpectation (ω.density f) _=0
  rw [marginal,partialDensity_dual,word_lift_face,expectation_apply,Matrix.trace_mul_comm,kill,Matrix.trace_zero]

theorem planeEnergyExcess_zero_iff {k : ℕ} (hk : 0<k) (z : ℝ) (ω : InfiniteSpinState (Plane × Fin k))
    (hi : TranslationInvariant ω) (hp : PhysicalPlaneState ω) :
    planeEnergyExcess z ω=0 ↔ InfiniteFrustrationFree ω z := by
  constructor
  · intro he
    have hc : (1/(2*k):ℝ)≠0 := by positivity
    have hsum := (mul_eq_zero.mp he).resolve_left hc
    have h0 (o : Bool) (p : Fin 3 → Fin k) : planeFaceEnergy z ω (0,o) p=0 := by
      have h := localFace_nonneg z ω (0,o) p
      apply Complex.ext
      · exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun t _ => (Complex.nonneg_iff.mp (localFace_nonneg z ω (0,t.1) t.2)).1)).mp hsum (o,p) (Finset.mem_univ _)
      · exact (Complex.nonneg_iff.mp h).2.symm
    intro R t
    refine ⟨hp R t,?_⟩
    rintro f ⟨q,π,hf⟩
    let g := π.symm.toEmbedding.trans f
    let p (i) := (g i).2
    have eq : g.trans (patchSites R k)=planeFace q p := by
      apply Function.Embedding.ext
      intro i
      refine Prod.ext ?_ (by rfl)
      change (f (π.symm i)).1.val=triSites q i
      simpa only [Equiv.apply_symm_apply] using hf (π.symm i)
    have hE := h0 q.2 p
    have shift := hi q.1 (planeFace (0,q.2) p)
    rw [translated_face] at shift
    change localExpectation (ω.density (planeFace (0,q.2) p)) _=0 at hE
    rw [← shift,← eq,ω.consistent,partialDensity_dual,word_lift_face] at hE
    have kill := expectation_zero_product _ _ (ω.positive _) (lift_positive g (physical_posSemidef z)) hE
    apply relabel_face (f:=g) (g:=f) π
      (fun j => show f j=f (π.symm (π j)) by rw [π.symm_apply_apply]) z _
    funext s
    exact congrFun (congrFun kill s) t
  · intro h
    simp [planeEnergyExcess,face_energy_zero_of_ff z ω h]

end Baxter.XYZ
