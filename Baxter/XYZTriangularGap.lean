/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTrialSymmetry
import Baxter.XYZTrialLocal
import Baxter.XYZTrialEnergy
import Baxter.XYZTrialIncidence
import Baxter.XYZTorusWave
import Baxter.XYZTriangularFinite

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Baxter.XYZ

private theorem form_as_faces {x y k : ℕ} [NeZero x] [NeZero y]
    (hx : 3∣x) (hy : 3∣y) (hk : 0<k) (z : ℝ) (v : Word (Cell x y × Fin k) → ℂ) :
    (star v ⬝ᵥ ((triangularH hx hy k z-triangularEnergy x y k z • 1) *ᵥ v)).re =
      (1/(2*k) : ℝ) * ∑ t, (star v ⬝ᵥ (liftFace (triangularConstituents hx hy t)
        (h z-e z • 1) *ᵥ v)).re := by
  rw [triangularH,triangular_energy_eq hk,← smul_smul,← smul_sub,volume_shift,smul_mulVec,
    Matrix.sum_mulVec,dotProduct_smul,dotProduct_sum,smul_eq_mul]
  have hscale : (1/(2*(k:ℂ))) = ((1/(2*(k:ℝ)) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
  rw [hscale,Complex.re_ofReal_mul,Complex.re_sum]

/-- A concrete nonzero on-site symmetric trial vector orthogonal to the entire
ground eigenspace, with the O(L⁻²) bound uniform in both rectangular periods. -/
theorem triangular_gap_trial_chord {x y k : ℕ} [NeZero x] [NeZero y]
    (hx : 3∣x) (hy : 3∣y) (hk : 0<k) (hL : 4≤max x y)
    (z : ℝ) (hz : 0<z) (hz' : z<1) :
    ∃ v : Word (Cell x y × Fin k) → ℂ, OnsiteSymmetric v ∧ v≠0 ∧
      (∀ g∈triangularGround hx hy k z, star g ⬝ᵥ v=0) ∧
      (star v ⬝ᵥ ((triangularH hx hy k z-triangularEnergy x y k z • 1) *ᵥ v)).re ≤
        (3*k*faceBound z*(waveStep (max x y))^2) * (star v ⬝ᵥ v).re := by
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨φ,d,a,ha,hunit,hcolour,hφ,hstep⟩ := torus_wave_sharp hx hy hL
  let c := triClass hx hy k
  let U := gapSpinors z ∘ c
  let B := gapTangents z ∘ c
  let W := oneDefect U B
  let weight := φ ∘ Prod.fst (β:=Fin k)
  let ψ := trialVector W weight
  let δ : ℝ := (waveStep (max x y))^2
  have ho (i j) (he : i≠j) : star (W i) ⬝ᵥ W j=0 :=
    oneDefect_orthogonal U B (fun r => by
      rw [star_dotProduct]; simp only [show star (U r) ⬝ᵥ B r=0 from gapTangents_orthogonal z (c r),star_zero]) i j he
  have hw (i) : W i ≠ 0 := oneDefect_ne_zero U B (fun j => gapSpinors_ne_zero z (c j))
    (fun j => gapTangents_ne_zero hz' (c j)) i
  have hψ : ψ≠0 := by
    have hp := trial_mass_pos W ho hw weight (fun i h => by
      have H := hunit i.1; change Complex.normSq (weight i) = 1 at H; simp [h] at H)
    intro he; change trialVector W weight=0 at he; simp [he] at hp
  have normψ : (star ψ ⬝ᵥ ψ).re = ∑ i,(star (W i) ⬝ᵥ W i).re := by
    simp only [ψ,trial_inner W ho,weight,Function.comp_apply,hunit,Complex.ofReal_one,one_mul,Complex.re_sum]
  refine ⟨ψ,trial_onsite k (gapSpinors z ∘ triColour hx hy) (gapTangents z ∘ triColour hx hy) φ,
    hψ,?_,?_⟩
  · let p := (Equiv.addRight d).prodCongr (Equiv.refl (Fin k))
    have cc (i) : c (p i)=c i := hcolour i.1
    have scale := trial_reindex U B p (fun i => congrArg (gapSpinors z) (cc i)) (fun i => congrArg (gapTangents z) (cc i))
      weight a (fun i => hφ i.1)
    intro g hg
    apply character_orthogonal p g ψ a ha _ scale
    rw [(triangular_finite x y hx hy k hk z hz hz').1] at hg
    induction hg using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u,_,rfl⟩ := hv
      exact coherent_reindex _ p (fun i => congrArg u (cc i))
    | zero => simp
    | add v w _ _ hv hw' => intro s; simp [hv s,hw' s]
    | smul t v _ hv => intro s; simp [hv s]
  · have H (t) : (star ψ ⬝ᵥ (liftFace (triangularConstituents hx hy t) (h z-e z • 1) *ᵥ ψ)).re ≤
        faceBound z * (δ * ∑ j,(star (W (triangularConstituents hx hy t j)) ⬝ᵥ W (triangularConstituents hx hy t j)).re) := by
      let f := triangularConstituents hx hy t
      have hc : Function.Injective (c ∘ f) := triangular_colours hx hy t.1
      have hp : Phase z (U (f 0)) (U (f 1)) (U (f 2)) :=
        phase_permute z (gapSpinors z) (gapSpinors_phase hz.le) (c ∘ f) hc
      exact trial_face_upper z f W ho weight (φ t.1.1) (fun i hi => off_face_variation z f U B i hi hp)
        (local_tangent_sum z hz.le c f hc hp) δ (hstep t.1)
    rw [form_as_faces hx hy hk,normψ]
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => H t) (by positivity : 0≤(1/(2*k):ℝ))).trans
    simp only [← Finset.mul_sum]
    rw [sum_face_incidence hx hy k (fun i => (star (W i) ⬝ᵥ W i).re)]
    dsimp only [δ]
    have hk' : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
    apply le_of_eq
    field_simp
    ring

theorem triangular_gap_trial {x y k : ℕ} [NeZero x] [NeZero y]
    (hx : 3∣x) (hy : 3∣y) (hk : 0<k) (hL : 4≤max x y)
    (z : ℝ) (hz : 0<z) (hz' : z<1) :
    ∃ v : Word (Cell x y × Fin k) → ℂ, OnsiteSymmetric v ∧ v≠0 ∧
      (∀ g∈triangularGround hx hy k z, star g ⬝ᵥ v=0) ∧
      (star v ⬝ᵥ ((triangularH hx hy k z-triangularEnergy x y k z • 1) *ᵥ v)).re ≤
        (3*k*faceBound z*(2*Real.pi/(max x y:ℕ))^2) * (star v ⬝ᵥ v).re := by
  obtain ⟨v,hs,hv,ho,he⟩ := triangular_gap_trial_chord hx hy hk hL z hz hz'
  refine ⟨v,hs,hv,ho,he.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (waveStep_le _) 2)
      (mul_nonneg (by positivity) (faceBound_nonneg z)))
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1

end Baxter.XYZ
