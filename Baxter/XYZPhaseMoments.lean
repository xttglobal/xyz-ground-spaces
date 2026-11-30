/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCubeDimension
import Baxter.XYZFace
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
open Filter Topology
namespace Baxter.XYZ

def affineMoments (n : ℕ) (x y t : ℂ) (j : Box n) : ℂ := x^j.1.val * y^j.2.1.val * t^j.2.2.val

def AffinePhase (z x y t : ℂ) : Prop :=
  z+x*y+y*t+t*x = 0 ∧ x+y+t+z*x*y*t = 0

theorem affine_phase_iff (z x y t : ℂ) :
    Phase z (slope x) (slope y) (slope t) ↔ AffinePhase z x y t := by
  simp [Phase, F, G, slope, AffinePhase, mul_comm, mul_left_comm, add_comm,
    add_left_comm, add_assoc]

def affineSpan (z : ℂ) (n : ℕ) : Submodule ℂ (Box n → ℂ) :=
  Submodule.span ℂ {w | ∃ x y t, AffinePhase z x y t ∧ w = affineMoments n x y t}

theorem affine_le_cubeSpace (z : ℂ) (n : ℕ) : affineSpan z n ≤ cubeSpace z n := by
  apply Submodule.span_le.mpr
  rintro w ⟨x,y,t,⟨hf,hg⟩,rfl⟩ i hi j hj k hk
  simp only [readBox, indexBox, affineMoments, Fin.val_ofNat]
  simp only [Nat.mod_eq_of_lt (show i < n+1 by omega), Nat.mod_eq_of_lt (show i+1 < n+1 by omega),
    Nat.mod_eq_of_lt (show j < n+1 by omega), Nat.mod_eq_of_lt (show j+1 < n+1 by omega),
    Nat.mod_eq_of_lt (show k < n+1 by omega), Nat.mod_eq_of_lt (show k+1 < n+1 by omega), pow_succ]
  exact ⟨by linear_combination (x^i*y^j*t^k)*hf, by linear_combination (x^i*y^j*t^k)*hg⟩

def truncate (n : ℕ) : (Box (n+1) → ℂ) →ₗ[ℂ] (Box n → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun j => (j.1.castSucc,j.2.1.castSucc,j.2.2.castSucc))

theorem truncate_span (z : ℂ) (n : ℕ) : (affineSpan z (n+1)).map (truncate n) = affineSpan z n := by
  rw [affineSpan, Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext w
  change (∃ a, (∃ x y t, AffinePhase z x y t ∧ a = affineMoments (n+1) x y t) ∧ truncate n a = w) ↔ _
  constructor
  · rintro ⟨_,⟨x,y,t,h,rfl⟩,rfl⟩
    exact ⟨x,y,t,h,rfl⟩
  · rintro ⟨x,y,t,h,rfl⟩
    exact ⟨_,⟨x,y,t,h,rfl⟩,rfl⟩

/-- A homogeneous tensor near the divisor where the first spinor is (0,1).
The other two spinors are (1,y) and (1,t). -/
def atBoundary (n : ℕ) (u y t : ℝ) (j : Box n) : ℂ :=
  (u:ℂ)^(n-j.1.val) * (y:ℂ)^j.2.1.val * (t:ℂ)^j.2.2.val

private theorem homogeneous_mem {z u y t : ℝ} (n : ℕ) (hu : u ≠ 0)
    (hf : z*u + y+t+u*y*t = 0) (hg : 1+u*y+u*t+z*y*t = 0) :
    atBoundary n u y t ∈ affineSpan z n := by
  have huc : (u:ℂ) ≠ 0 := by exact_mod_cast hu
  have h : AffinePhase z ((u:ℂ)⁻¹) y t := by
    have hF : (z:ℂ)*u + y+t+u*y*t = 0 := by exact_mod_cast hf
    have hG : (1:ℂ)+u*y+u*t+z*y*t = 0 := by exact_mod_cast hg
    constructor <;> field_simp <;> first | linear_combination hF | linear_combination hG
  have ha := (affineSpan z n).smul_mem ((u:ℂ)^n)
    (Submodule.subset_span (show ∃ x v b, AffinePhase z x v b ∧
      affineMoments n ((u:ℂ)⁻¹) y t = affineMoments n x v b from ⟨_,_,_,h,rfl⟩))
  convert ha using 1
  funext j
  simp only [atBoundary, Pi.smul_apply, smul_eq_mul, affineMoments, inv_pow]
  have he : (u:ℂ)^n = (u:ℂ)^(n-j.1.val) * (u:ℂ)^j.1.val := by
    rw [← pow_add, Nat.sub_add_cancel (show j.1.val ≤ n by omega)]
  rw [he]
  field_simp

private def disc (z u : ℝ) := ((z^2-1)*u)^2 - 4*(z-u^2)*(z*u^2-1)
private def branchY (z ε u : ℝ) := (-((z^2-1)*u) + ε*Real.sqrt (disc z u))/(2*(z-u^2))
private def branchT (z ε u : ℝ) := -(z*u + branchY z ε u)/(1+u*branchY z ε u)

def boundarySlope (z : ℝ) := Real.sqrt (4*z)/(2*z)

/-- The two boundary products belong to the span of affine phase products.
This proves the extension over infinity from explicit real branches. -/
theorem boundary_mem (z : ℝ) (hz : 0 < z) (n : ℕ) (ε : ℝ) (hε : ε^2=1) :
    atBoundary n 0 (ε*boundarySlope z) (-(ε*boundarySlope z)) ∈ affineSpan z n := by
  have hA : ContinuousAt (fun u : ℝ => 2*(z-u^2)) 0 := by fun_prop
  have hY : ContinuousAt (branchY z ε) 0 := by
    unfold branchY disc
    fun_prop (disch := simp [hz.ne'])
  have hB : ContinuousAt (fun u : ℝ => 1+u*branchY z ε u) 0 := by fun_prop
  have hT : ContinuousAt (branchT z ε) 0 := by
    unfold branchT
    fun_prop (disch := simp)
  have hY0 : branchY z ε 0 = ε*boundarySlope z := by
    simp [branchY, disc, boundarySlope]; ring
  have hT0 : branchT z ε 0 = -(ε*boundarySlope z) := by simp [branchT,hY0]
  have ht : ContinuousAt (fun u : ℝ => atBoundary n u (branchY z ε u) (branchT z ε u)) 0 := by
    apply continuousAt_pi.mpr
    intro j
    unfold atBoundary
    fun_prop
  have hdisc : ∀ᶠ u in 𝓝 (0:ℝ), 0 < disc z u := by
    apply ContinuousAt.eventually_lt continuousAt_const (by unfold disc; fun_prop)
    simp [disc,hz]
  have hane := hA.eventually_ne (show 2*(z-(0:ℝ)^2) ≠ 0 by simp [hz.ne'])
  have hbne := hB.eventually_ne (show 1+(0:ℝ)*branchY z ε 0 ≠ 0 by simp)
  have hevent : ∀ᶠ u in 𝓝[≠] (0:ℝ),
      atBoundary n u (branchY z ε u) (branchT z ε u) ∈ affineSpan z n := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hdisc, nhdsWithin_le_nhds hane,
      nhdsWithin_le_nhds hbne] with u hu hd h₁ h₂
    have root : (z-u^2)*(branchY z ε u)^2 + (z^2-1)*u*branchY z ε u + (z*u^2-1) = 0 := by
      let a := z-u^2
      let b := (z^2-1)*u
      let c := z*u^2-1
      let s := ε*Real.sqrt (disc z u)
      let y := branchY z ε u
      have hy : (2*a)*y = -b+s := by
        change (2*a)*((-b+s)/(2*a)) = -b+s
        exact mul_div_cancel₀ _ h₁
      have hs : s^2 = b^2-4*a*c := by
        dsimp only [s]
        rw [mul_pow, hε, one_mul, Real.sq_sqrt hd.le]
        rfl
      have ha : a ≠ 0 := right_ne_zero_of_mul h₁
      change a*y^2+b*y+c = 0
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) ha)
      linear_combination (2*a*y+b+s)*hy + hs
    apply homogeneous_mem n hu
    · unfold branchT
      field_simp
      ring
    · unfold branchT
      field_simp
      linear_combination -root
  have mem := (affineSpan (z:ℂ) n).closed_of_finiteDimensional.mem_of_tendsto
    (ht.tendsto.mono_left nhdsWithin_le_nhds) hevent
  rw [hY0,hT0] at mem
  exact mem

end Baxter.XYZ
