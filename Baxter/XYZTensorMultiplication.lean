/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZQuantumMeasurements

noncomputable section
open Matrix
namespace Baxter.XYZ

theorem tensor_mul {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (A B : I → Matrix V V ℂ) : siteTensor A * siteTensor B = siteTensor (fun i => A i*B i) := by
  ext s t
  simp only [Matrix.mul_apply,siteTensor,Matrix.of_apply,← Finset.prod_mul_distrib,Fintype.prod_sum]

theorem tensor_conjTranspose {I V : Type*} [Fintype I] (A : I → Matrix V V ℂ) :
    (siteTensor A)ᴴ=siteTensor (fun i => (A i)ᴴ) := by
  ext s t
  simp [siteTensor,Matrix.conjTranspose_apply]

theorem tensor_scalar_factors {I V : Type*} [Fintype I] (r : I → ℂ) (A : I → Matrix V V ℂ) :
    siteTensor (fun i => r i • A i)=(∏ i,r i) • siteTensor A := by
  ext s t
  simp [siteTensor,Matrix.smul_apply,Finset.prod_mul_distrib]

end Baxter.XYZ
