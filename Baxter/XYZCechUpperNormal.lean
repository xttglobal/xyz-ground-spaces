/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechUpperMove

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

/-- It suffices to check the summands on the exterior basis to prove
membership in an arbitrary linear subspace of row families. -/
theorem subsetFamily_mem {K : SubsetRows (Fin k)} (P : Submodule ℂ K.family)
    (v : K.family) (hv : ∀ U, (Pi.single U (v U) : K.family) ∈ P) : v ∈ P := by
  classical
  have he : (∑ U : Finset (Fin k), (Pi.single U (v U) : K.family)) = v := by
    funext S
    rw [Finset.sum_apply,Finset.sum_eq_single S]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  rw [←he]
  exact P.sum_mem (fun U _ => hv U)

theorem move_fixed (hx : 2 ≤ x) (hy : 2 ≤ y) (d g : Cell x y × Bool)
    (hs : g.2=d.2) (hne : g≠d) :
    fixedDouble e index z d ≤ LinearMap.range (topExterior e index z).boundary ⊔ fixedDouble e index z g := by
  intro v hv
  apply subsetFamily_mem
  intro S
  by_cases hd : doubleAt index S d
  · exact move_double e index z hx hy S (doubleAt_card e index S d hd) d g hd hs hne (v S)
  · rw [((mem_fixedDouble e index z d v).mp hv S).2 hd,Pi.single_zero]
    exact Submodule.zero_mem _

def pivotResidual : Submodule ℂ (topExterior e index z).family :=
  fixedDouble e index z (0,false) ⊔ fixedDouble e index z (0,true)

/-- Every class in the one-double row is homologous to a residual
supported at the designated pivot face on each colour. -/
theorem upper_normal_form (hx : 2 ≤ x) (hy : 2 ≤ y)
    (v : (topExterior e index z).family) (hv : ∀ S, S.card≠n+1 → v S=0) :
    v ∈ LinearMap.range (topExterior e index z).boundary ⊔ pivotResidual e index z := by
  classical
  let K := topExterior e index z
  apply subsetFamily_mem
  intro S
  by_cases hc : S.card=n+1
  · by_cases hh : doubledSubset index S
    · obtain ⟨d,hd⟩ := (doubled_profile_iff index S).mp hh
      let g : Cell x y × Bool := (0,d.2)
      have hr : fixedDouble e index z g ≤ pivotResidual e index z := by
        rcases d with ⟨u,_|_⟩
        · exact le_sup_left
        · exact le_sup_right
      apply (sup_le_sup_left hr (LinearMap.range K.boundary))
      by_cases he : g=d
      · obtain ⟨u,hu,_⟩ := outside_pair hx hy (0 : Cell x y) 0
        let h : Cell x y × Bool := (u,d.2)
        have hne : h≠g := fun he => hu (congrArg Prod.fst he)
        have mv := move_double e index z hx hy S hc d h hd rfl (he ▸ hne) (v S)
        exact (sup_le le_sup_left (move_fixed e index z hx hy h g rfl hne.symm)) mv
      · exact move_double e index z hx hy S hc d g hd rfl he (v S)
    · have hz : (v S : K.term S)=0 := one_double_top_absent e index hx hy S hc hh (v S)
      rw [hz,Pi.single_zero]
      exact Submodule.zero_mem _
  · rw [hv S hc,Pi.single_zero]
    exact Submodule.zero_mem _

end Baxter.XYZ.Cech
