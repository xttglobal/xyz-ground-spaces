/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeArraySquare
import Baxter.XYZKagomeKoszulPresentation
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Descent of a signed exterior Koszul primitive from local
complete-intersection presentations at the supported maximal ideals. -/
noncomputable section
namespace Baxter.XYZ.LocalKoszul

variable {k : ℕ} {R : Type*} [CommRing R]

def boundaryScalars (f : Fin k → R) (v : ExteriorArray k R) : Ideal R where
  carrier := {r | ∃ b,arrayLinear f b=r • v}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by rintro r s ⟨b,hb⟩ ⟨a,ha⟩; exact ⟨b+a,by rw [map_add,hb,ha,add_smul]⟩
  smul_mem' := by rintro r s ⟨b,hb⟩; exact ⟨r • b,by rw [map_smul,hb,smul_smul]; rfl⟩

theorem row_ideal_annihilates (f : Fin k → R) (v : ExteriorArray k R) (closed : arrayD f v=0) :
    generated (List.ofFn f)≤boundaryScalars f v := by
  intro r hr
  have n := generated_null (List.ofFn f) hr
  rw [←arrayComplex_eq] at n
  obtain ⟨h,hh⟩ := n
  let E := arrayEquiv f
  refine ⟨E.symm (h (E v)),E.injective ?_⟩
  rw [arrayLinear_apply,←arrayEquiv_d,E.apply_symm_apply,map_smul]
  have H := hh (E v)
  rwa [arrayEquiv_d,closed,map_zero,map_zero,add_zero] at H

theorem reduction_array_detects (f : Fin k → R) (regular : List R) (h : Regular regular)
    (same : generated (List.ofFn f)=generated regular)
    (v : ExteriorArray k R) (hv : arrayD f v=0) (coeff : ∀ S,v S∈generated (List.ofFn f)) :
    ∃ b,arrayD f b=v := by
  let I := generated (List.ofFn f)
  have H := detection_of_regular_presentation (List.ofFn f) regular h same
  rw [←arrayComplex_eq] at H
  let E := arrayEquiv f
  have mem : v∈I • (⊤ : Submodule R (ExteriorArray k R)) := by
    have eq : v=∑ S : Finset (Fin k),v S • Pi.single S (1:R) := by
      funext S
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      simp
    rw [eq]
    apply Submodule.sum_mem
    intro S _
    exact Submodule.smul_mem_smul (coeff S) Submodule.mem_top
  obtain ⟨b,hb⟩ := H (E v) (by rw [arrayEquiv_d,hv,map_zero])
    (Submodule.smul_top_le_comap_smul_top I E.toLinearMap mem)
  exact ⟨E.symm b,E.injective (by rw [←arrayEquiv_d,E.apply_symm_apply,hb])⟩

theorem descend_at_maximals [IsDomain R] (f : Fin k → R) (v : ExteriorArray k R) (hv : arrayD f v=0)
    (lift : ∀ (P : Ideal R) [P.IsMaximal],generated (List.ofFn f)≤P →
      ∃ b : ExteriorArray k (Localization.AtPrime P),
        arrayD (algebraMap R (Localization.AtPrime P) ∘ f) b=(fun S => algebraMap R _ (v S))) :
    ∃ b,arrayD f b=v := by
  let I := boundaryScalars f v
  suffices one : (1:R)∈I by
    obtain ⟨b,hb⟩ := one
    exact ⟨b,by simpa only [arrayLinear_apply,one_smul] using hb⟩
  by_contra no
  have ne : I≠⊤ := fun e => no (e ▸ Submodule.mem_top)
  obtain ⟨P,hP,le⟩ := Ideal.exists_le_maximal I ne
  letI : P.IsMaximal := hP
  let A := Localization.AtPrime P
  let φ := algebraMap R A
  obtain ⟨b,hb⟩ := lift P ((row_ideal_annihilates f v hv).trans le)
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite P.primeCompl b
  choose B hB using hs
  have E : (fun S => φ (B S))= φ s.val • b := funext (fun S => by simpa [φ,Algebra.smul_def] using hB S)
  have F := arrayD_map φ f B
  rw [E,←arrayLinear_apply (φ ∘ f),map_smul,arrayLinear_apply,hb] at F
  have inj : Function.Injective φ := IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
  have he : arrayLinear f B=s.val • v := by
    rw [arrayLinear_apply]
    funext S
    apply inj
    exact (congrFun F S).trans (map_mul φ _ _).symm
  exact s.property (le (show s.val∈I from ⟨B,he⟩))

end Baxter.XYZ.LocalKoszul
