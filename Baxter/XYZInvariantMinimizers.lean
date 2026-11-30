/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlaneEnergyDensity
import Baxter.XYZPlaneProducts
import Baxter.XYZGapTangent

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

private theorem normalized_spinor {w : Spinor} (hw : w≠0) :
    ∃ a : ℂ, star (a • w) ⬝ᵥ (a • w)=1 := by
  let N := (star w ⬝ᵥ w).re
  have hN : 0<N := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hw)).1
  let r : ℝ := Real.sqrt N
  have hr : 0<r := Real.sqrt_pos.mpr hN
  have eq : star w ⬝ᵥ w=(r:ℂ)^2 := by
    calc
      _ = (N:ℂ) := Complex.eq_re_of_ofReal_le (r:=0) (dotProduct_star_self_nonneg w)
      _ = (r:ℂ)^2 := by exact_mod_cast (Real.sq_sqrt hN.le).symm
  refine ⟨(r:ℂ)⁻¹,?_⟩
  rw [star_smul,smul_dotProduct,dotProduct_smul,eq]
  simp only [smul_eq_mul,star_inv₀,RCLike.star_def,Complex.conj_ofReal]
  field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']

private theorem phase_density_exists (z : ℝ) (hz : 0≤z) : ∃ D,IsPhaseDensity z D := by
  let u := gapSpinors z
  choose a ha using fun i => normalized_spinor (gapSpinors_ne_zero z i)
  let v i := a i • u i
  refine ⟨fun i => vecMulVec (v i) (star (v i)),v,fun i => ⟨ha i,rfl⟩,?_⟩
  obtain ⟨hf,hg⟩ := gapSpinors_phase hz
  change F z (u 0) (u 1) (u 2)=0 at hf
  change G z (u 0) (u 1) (u 2)=0 at hg
  constructor
  · simp only [v,F,Pi.smul_apply,smul_eq_mul] at hf ⊢
    linear_combination a 0*a 1*a 2*hf
  · simp only [v,G,Pi.smul_apply,smul_eq_mul] at hg ⊢
    linear_combination a 0*a 1*a 2*hg

private theorem permute_density {z : ℝ} {D : Fin 3 → QubitOp} (hd : IsPhaseDensity z D)
    (c : Equiv.Perm (Fin 3)) : IsPhaseDensity z (D ∘ c) := by
  obtain ⟨u,hu,hp⟩ := hd
  exact ⟨u ∘ c,fun i => hu (c i),phase_permute z u hp _ c.injective⟩

private theorem partial_mean {I J : Type} [Fintype I] [Fintype J] (e : I ↪ J)
    (A : Fin 3 → Matrix (Word J) (Word J) ℂ) :
    partialDensity e ((1/3:ℂ) • ∑ c,A c)=(1/3:ℂ) • ∑ c,partialDensity e (A c) := by
  classical
  ext s t
  simp only [partialDensity,spectatorSum,Matrix.of_apply,Matrix.smul_apply,Matrix.sum_apply,
    smul_eq_mul,←Finset.mul_sum]
  rw [Finset.sum_comm]

private def meanStates {A : Type} (φ : Fin 3 → InfiniteSpinState A) : InfiniteSpinState A where
  density f := (1/3:ℂ) • ∑ c,(φ c).density f
  positive f := (posSemidef_sum _ (fun c _ => (φ c).positive f)).smul (by norm_num [Complex.nonneg_iff])
  normalized f := by
    rw [trace_smul,trace_sum]
    simp [(φ _).normalized,Finset.sum_const,smul_eq_mul]
  consistent f e := by
    rw [partial_mean]
    simp only [(φ _).consistent]

private theorem colour_add (u v : Plane) : planeColour (u+v)=planeColour u+planeColour v := by
  unfold planeColour planeInteger
  change Int.castRingHom (ZMod 3) (((u.1:ℤ)+v.1)-((u.2:ℤ)+v.2))=_
  have e : ((u.1:ℤ)+v.1)-((u.2:ℤ)+v.2)=((u.1:ℤ)-u.2)+((v.1:ℤ)-v.2) := by abel
  exact (congrArg (Int.castRingHom (ZMod 3)) e).trans (map_add (Int.castRingHom (ZMod 3)) _ _)

/-- Averaging the three translates of an explicit phase gives a
translation-invariant physical state attaining the lower energy bound. -/
theorem invariant_plane_attains {k : ℕ} (z : ℝ) (hz : 0≤z) :
    ∃ ω : InfiniteSpinState (Plane × Fin k),
      TranslationInvariant ω ∧ PhysicalPlaneState ω ∧ InfiniteFrustrationFree ω z := by
  obtain ⟨D,hd⟩ := phase_density_exists z hz
  let c (a : Fin 3) := Equiv.addRight a
  let φ (a : Fin 3) := coherentPlaneState k z (D ∘ c a) (permute_density hd (c a))
  let ω := meanStates φ
  have ff : InfiniteFrustrationFree ω z := by
    intro R t
    apply (mem_planeLocalSpace R z _).mp
    have H (a : Fin 3) : (fun s => (φ a).density (patchSites R k) s t)∈planeLocalSpace R z :=
      (mem_planeLocalSpace R z _).mpr (coherentPlane_frustrationFree k z _ (permute_density hd (c a)) R t)
    have he : (fun s => ω.density (patchSites R k) s t) =
        (1/3:ℂ) • ∑ a : Fin 3,(fun s => (φ a).density (patchSites R k) s t) := by
      funext s; simp [ω,meanStates,Matrix.sum_apply,Finset.sum_apply]
    rw [he]
    exact (planeLocalSpace R z).smul_mem _ (Submodule.sum_mem _ fun a _ => H a)
  refine ⟨ω,?_,fun R t => (ff R t).1,ff⟩
  intro u I _ _ f
  let shift := Equiv.addRight (G:=Fin 3) (planeColour u)
  have eq (a : Fin 3) : (φ a).density (f.trans (planeTranslation k u).toEmbedding)=(φ (shift a)).density f := by
    apply congrArg siteTensor
    funext i
    let co (v : Plane) : Fin 3 := planeColour v
    have addco (v w : Plane) : co (v+w)=co v+co w := colour_add v w
    change D (co (u+(f i).1)+a)=D (co (f i).1+(a+co u))
    rw [addco]; congr 1; abel
  change (1/3:ℂ) • ∑ a,(φ a).density _=(1/3:ℂ) • ∑ a,(φ a).density f
  simp only [eq]
  exact congrArg ((1/3:ℂ) • ·) (Equiv.sum_comp shift (fun a => (φ a).density f))

/-- Among translation-invariant physical spin states, minimizing the energy
density over all such states is equivalent to minimizing every local triangle. -/
theorem invariant_energy_minimizers {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0≤z)
    (ω : InfiniteSpinState (Plane × Fin k)) (hi : TranslationInvariant ω) (hp : PhysicalPlaneState ω) :
    (∀ η : InfiniteSpinState (Plane × Fin k),TranslationInvariant η → PhysicalPlaneState η →
      planeEnergyExcess z ω≤planeEnergyExcess z η) ↔ InfiniteFrustrationFree ω z := by
  rw [←planeEnergyExcess_zero_iff hk z ω hi hp]
  constructor
  · intro h
    obtain ⟨η,ht,hs,hf⟩ := invariant_plane_attains (k:=k) z hz
    exact le_antisymm ((h η ht hs).trans_eq ((planeEnergyExcess_zero_iff hk z η ht hs).mpr hf))
      (planeEnergyExcess_nonneg z ω)
  · intro h η _ _
    rw [h]
    exact planeEnergyExcess_nonneg z η

end Baxter.XYZ
