/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTriangularFinite
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open Matrix Set
namespace Baxter.XYZ

private def sampleMatrix {I : Type} [Fintype I] {d : ℕ} (c : I → Fin 3)
    (a : Fin d → Fin 3 → Spinor) : Matrix (Word I) (Fin d) ℂ :=
  fun s j => productVector (a j ∘ c) s

private def sampleDet {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} (c : I → Fin 3)
    (L : Matrix (Fin d) (Word I) ℂ) : MvPolynomial (Fin d × Fin 3 × Bool) ℂ :=
  Matrix.det (of fun i j => ∑ s : Word I,MvPolynomial.C (L i s) *
    ∏ p : I,(MvPolynomial.X (j,c p,s p) : MvPolynomial (Fin d × Fin 3 × Bool) ℂ))

private theorem eval_sampleDet {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} (c : I → Fin 3)
    (L : Matrix (Fin d) (Word I) ℂ) (a : Fin d → Fin 3 → Spinor) :
    MvPolynomial.eval (fun p : Fin d × Fin 3 × Bool => a p.1 p.2.1 p.2.2) (sampleDet c L)=
      (L*sampleMatrix c a).det := by
  unfold sampleDet
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp [Matrix.mul_apply,sampleMatrix,productVector]

/-- An explicit polynomial rank test on samples of the homogeneous
ordered phase curve. It takes value one at a sample of the required size;
every phase sample in its nonvanishing locus is a ground-space basis. -/
theorem triangular_generic_phase_basis {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3∣x) (hy : 3∣y)
    (hk : 0<k) (z : ℝ) (hz : 0<z) (h1 : z<1) :
    let d := 2*k*(x*y)
    let good (a : Fin d → Fin 3 → Spinor) := ∀ j,Phase z (a j 0) (a j 1) (a j 2)
    let v (a : Fin d → Fin 3 → Spinor) (j : Fin d) := productVector (a j ∘ triClass hx hy k)
    ∃ P : MvPolynomial (Fin d × Fin 3 × Bool) ℂ,
      (∃ a,good a ∧ MvPolynomial.eval (fun p => a p.1 p.2.1 p.2.2) P=1) ∧
      ∀ a,good a → MvPolynomial.eval (fun p => a p.1 p.2.1 p.2.2) P≠0 →
        LinearIndependent ℂ (v a) ∧ Submodule.span ℂ (Set.range (v a))=triangularGround hx hy k z := by
  classical
  let d := 2*k*(x*y)
  let c := triClass hx hy k
  let G := triangularGround hx hy k z
  let S : Set (Word (Cell x y × Fin k) → ℂ) :=
    {v | ∃ a : Fin 3 → Spinor,Phase z (a 0) (a 1) (a 2) ∧ v=productVector (a ∘ c)}
  have ⟨sp,dim⟩ := triangular_finite x y hx hy k hk z hz h1
  change G=Submodule.span ℂ S at sp
  change Module.finrank ℂ G=d at dim
  have samp := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  rw [←sp,dim] at samp
  obtain ⟨f,hf,_,ind⟩ := samp
  choose a ha af using hf
  let A := sampleMatrix c a
  have cols : A.col=f := funext fun j => (af j).symm
  have inj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff.mpr (cols ▸ ind)
  obtain ⟨T,inv⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let L := LinearMap.toMatrix' T
  have unit : L*A=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,Matrix.toLin'_toMatrix']
    exact inv
  refine ⟨sampleDet c L,⟨a,ha,?_⟩,?_⟩
  · rw [eval_sampleDet,show L*sampleMatrix c a=1 from unit,Matrix.det_one]
  · intro b hb test
    rw [eval_sampleDet] at test
    have independent := Matrix.linearIndependent_cols_of_det_ne_zero test
    have bi : LinearIndependent ℂ (sampleMatrix c b).col := LinearIndependent.of_comp L.mulVecLin independent
    change LinearIndependent ℂ (sampleMatrix c b).col ∧ Submodule.span ℂ (Set.range (sampleMatrix c b).col)=G
    refine ⟨bi,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
    · rw [sp]
      apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨b j,hb j,rfl⟩
    · rw [dim,finrank_span_eq_card bi,Fintype.card_fin]

end Baxter.XYZ

