/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourSpectralBound
import Baxter.XYZColourCrystal

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

/-- An ordered vertical word with k occurrences of each of the three colours. -/
abbrev BalancedWord (k : ℕ) := {w : Fin (3*k) → Fin 3 // ∀ d, wordCount w d=k}

/-- The physical transfer restricted to the balanced population, with the
anisotropic vertex weights on each row filling. -/
def balancedCrystal (k : ℕ) [NeZero (3*k)] (s : ℝ) : Matrix (BalancedWord k) (BalancedWord k) ℝ :=
  Matrix.of fun v w => crystalTransfer (3*k) s (zrow v.val) (zrow w.val)

def balancedCritical (k : ℕ) [NeZero (3*k)] := (balancedCrystal k 1).map Complex.ofReal

theorem balancedCritical_apply (k : ℕ) [NeZero (3*k)] (v w : BalancedWord k) :
    balancedCritical k v w=physicalTransfer (3*k) v.val w.val := by
  change (crystalTransfer (3*k) 1 (zrow v.val) (zrow w.val):ℂ)=_
  rw [crystal_one]
  simp [physicalTransfer]

/-- The radius is the finite maximum over the roots of the characteristic
polynomial of the physical balanced block. -/
def balancedRadius (k : ℕ) [NeZero (3*k)] : NNReal :=
  ((balancedCritical k).charpoly.roots.toFinset).sup nnnorm

private theorem balanced_mem_spectrum (k : ℕ) [NeZero (3*k)] (value : ℂ)
    (u : (Fin (3*k) → Fin 3) → ℂ) (hu : u≠0) (he : physicalTransfer (3*k) *ᵥ u=value • u)
    (support : ∀ w,u w≠0 → ∀ d,wordCount w d=k) : value∈spectrum ℂ (balancedCritical k) := by
  classical
  let U : BalancedWord k → ℂ := fun w => u w.val
  have nz : U≠0 := by
    obtain ⟨w,hw⟩ : ∃ w,u w≠0 := by contrapose! hu; exact funext hu
    intro h
    exact hw (congrFun h ⟨w,support w hw⟩)
  have e : (balancedCritical k) *ᵥ U=value • U := by
    funext i
    have h := congrFun he i.val
    change (∑ j,physicalTransfer (3*k) i.val j*u j)=value*u i.val at h
    rw [←Fintype.sum_subtype_add_sum_subtype (fun w => ∀ d,wordCount w d=k)] at h
    have outside (w : {w : Fin (3*k) → Fin 3 // ¬∀ d,wordCount w d=k}) : u w.val=0 :=
      by_contra fun hn => w.property (support _ hn)
    simpa only [outside,mul_zero,Finset.sum_const_zero,add_zero,Matrix.mulVec,dotProduct,
      balancedCritical_apply,Pi.smul_apply,smul_eq_mul,U] using h
  rw [←Matrix.spectrum_toLin']
  apply Module.End.HasEigenvalue.mem_spectrum
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=U)
  exact ⟨Module.End.mem_eigenspace_iff.mpr e,nz⟩

/-- Upper bound for the rectangular colouring count in
terms of the finite spectral radius of the physical balanced block. -/
theorem physical_count_balanced_radius (x y : ℕ) [NeZero x] [NeZero y] :
    (Nat.card (Colouring x y):ℝ)^6≤
      (3^y*(x+1:ℝ)^3)^6*(3^(6*x)*(balancedRadius (2*x):ℝ)^y) := by
  apply physical_count_balanced_bound x y _ (NNReal.coe_nonneg _)
  intro value u hu he hw
  have h := balanced_mem_spectrum (2*x) value u hu he hw
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at h
  have mem := (Polynomial.mem_roots (balancedCritical (2*x)).charpoly_monic.ne_zero).mpr h
  exact_mod_cast (Finset.le_sup (f:=nnnorm) (Multiset.mem_toFinset.mpr mem))

end Baxter.XYZ.Honeycomb

