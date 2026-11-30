/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNestedVacuum
import Baxter.XYZColourBetheScattering

/-! Scalar exchange operators for the inhomogeneous nested transfer. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

def thinB (s u : K) := thinEntry s u 0 1

theorem distinct_ratio_ne {s u v : K} (hs : s≠0) (hv : v≠0) (h : u^6≠v^6) :
    distinctWeight s (u/v)≠0 := by
  apply mul_ne_zero (pow_ne_zero _ hs)
  rw [div_pow,sub_ne_zero,ne_eq,div_eq_iff (pow_ne_zero _ hv),one_mul]
  exact h

theorem thin_A_exchange {s u v : K} (hs : s≠0) (hu : u≠0) (hne : u^6≠v^6) :
    thinEntry s u 0 0*thinB s v=forwardF s u v • (thinB s v*thinEntry s u 0 0)-
      forwardG s u v • (thinB s u*thinEntry s v 0 0) := by
  let x := v/u
  have L := thin_RTT s (v/u) u 0 0 1 0
  rw [div_mul_cancel₀ v hu] at L
  change equalWeight s x • (thinB s v*thinEntry s u 0 0)+(0:K) • _=
    distinctWeight s x • (thinEntry s u 0 0*thinB s v)+exchange s x 1 2 • (thinB s u*thinEntry s v 0 0) at L
  rw [zero_smul,add_zero] at L
  have H := eq_sub_of_add_eq L.symm
  have reg := distinct_ratio_ne hs hu hne.symm
  rw [forwardF_ratio s u v hs hu hne.symm,forwardG_ratio s u v hs hu hne.symm]
  calc
    _=(distinctWeight s x)⁻¹ • (distinctWeight s x • (thinEntry s u 0 0*thinB s v)) := by rw [smul_smul,inv_mul_cancel₀ reg,one_smul]
    _=_ := by rw [H]; dsimp only [x]; module

theorem thin_D_exchange {s u v : K} (hs : s≠0) (hv : v≠0) (hne : u^6≠v^6) :
    thinEntry s u 1 1*thinB s v=backwardF s u v • (thinB s v*thinEntry s u 1 1)-
      backwardG s u v • (thinB s u*thinEntry s v 1 1) := by
  let x := u/v
  have L := thin_RTT s (u/v) v 1 0 1 1
  rw [div_mul_cancel₀ u hv] at L
  change distinctWeight s x • (thinEntry s u 1 1*thinB s v)+exchange s x 2 1 • (thinB s u*thinEntry s v 1 1)=
    equalWeight s x • (thinB s v*thinEntry s u 1 1)+(0:K) • _ at L
  rw [zero_smul,add_zero] at L
  have H := eq_sub_of_add_eq L
  have reg := distinct_ratio_ne hs hv hne
  rw [backwardF,forwardF_ratio s v u hs hv hne,backwardG_ratio s u v hs hv hne.symm]
  calc
    _=(distinctWeight s x)⁻¹ • (distinctWeight s x • (thinEntry s u 1 1*thinB s v)) := by rw [smul_smul,inv_mul_cancel₀ reg,one_smul]
    _=_ := by rw [H]; dsimp only [x]; module

theorem thin_B_commute {s u v : K} (hv : v≠0) (non : equalWeight s (u/v)≠0) :
    thinB s v*thinB s u=thinB s u*thinB s v := by
  have L := thin_RTT s (u/v) v 0 0 1 1
  rw [div_mul_cancel₀ u hv] at L
  change equalWeight s (u/v) • (thinB s u*thinB s v)+(0:K) • _=
    equalWeight s (u/v) • (thinB s v*thinB s u)+(0:K) • _ at L
  rw [zero_smul,add_zero,zero_smul,add_zero] at L
  exact (smul_right_injective _ non) L.symm

end Baxter.XYZ.Honeycomb.Bethe
