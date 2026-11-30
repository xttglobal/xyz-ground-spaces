/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Homotopy.Lifting

/-! Local implicit graphs and path lifting for compact root tubes. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Set Filter Topology

/-- In product coordinates, a locally unique continuous graph makes the projection a local
homeomorphism. Both neighborhoods may be relative to a parameter space with boundary. -/
theorem localHomeomorph_of_implicit_graphs {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    (T : Set (B × E))
    (charts : ∀ p : T, ∃ g : B → E,
      Tendsto (fun b => (b,g b)) (𝓝 p.val.1) (𝓝 p.val) ∧
      (∀ᶠ b in 𝓝 p.val.1, (b,g b) ∈ T) ∧
      ∀ᶠ q : T in 𝓝 p, g q.val.1 = q.val.2) :
    IsLocalHomeomorph (fun p : T => p.val.1) := by
  let π (p : T) := p.val.1
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have openMap : IsOpenMap π := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨V,hV,eq⟩ := isOpen_induced_iff.mp hU
    obtain ⟨g,lim,mem,_⟩ := charts p
    have hpV : p.val ∈ V := by rwa [←eq] at hp
    filter_upwards [mem,lim.eventually (hV.mem_nhds hpV)] with b hb hVb
    exact ⟨⟨(b,g b),hb⟩,by rw [←eq]; exact hVb,rfl⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro p
  obtain ⟨g,_,_,unique⟩ := charts p
  obtain ⟨U,sub,hU,hp⟩ := mem_nhds_iff.mp unique
  refine ⟨U,hU.mem_nhds hp,.of_continuous_injective_isOpenMap
    (hπ.comp continuous_subtype_val) ?_ (openMap.comp hU.isOpenMap_subtype_val)⟩
  intro x y eq
  apply Subtype.ext
  apply Subtype.ext
  have fst : x.val.val.1 = y.val.val.1 := eq
  apply Prod.ext fst
  exact (sub x.property).symm.trans ((congrArg g fst).trans (sub y.property))

/-- Lift the entire real parameter interval from a prescribed point in the initial fibre,
including the degenerate interval at zero. -/
theorem section_of_interval_cover {R : ℝ} (hR : 0≤R) {E : Type*} [TopologicalSpace E]
    {p : E → Icc (0:ℝ) R} (cov : IsCoveringMap p) (e : E)
    (pe : p e = ⟨0,le_rfl,hR⟩) :
    ∃ s : C(Icc (0:ℝ) R,E), s ⟨0,le_rfl,hR⟩ = e ∧ ∀ b, p (s b) = b := by
  let γ : C(unitInterval,Icc (0:ℝ) R) :=
    ⟨fun t => ⟨t.val*R,mul_nonneg t.property.1 hR,
      by simpa using mul_le_mul_of_nonneg_right t.property.2 hR⟩,
      (continuous_subtype_val.mul continuous_const).subtype_mk _⟩
  have γ0 : γ 0 = p e := by rw [pe]; exact Subtype.ext (zero_mul _)
  obtain ⟨Γ,lifts,start⟩ := cov.exists_path_lifts γ e γ0
  let τ : C(Icc (0:ℝ) R,unitInterval) :=
    ⟨fun b => ⟨b.val/R, div_nonneg b.property.1 hR,by
      rcases hR.eq_or_lt with h|h
      · simp [←h]
      · exact (div_le_one h).mpr b.property.2⟩,
      (continuous_subtype_val.div_const R).subtype_mk _⟩
  have τ0 : τ ⟨0,le_rfl,hR⟩ = 0 := Subtype.ext (zero_div _)
  refine ⟨Γ.comp τ,by change Γ (τ _) = e; rw [τ0,start],fun b => ?_⟩
  change p (Γ (τ b)) = b
  have lift : p (Γ (τ b)) = γ (τ b) := congrFun lifts (τ b)
  refine lift.trans (Subtype.ext ?_)
  change b.val/R*R = b.val
  rcases hR.eq_or_lt with h|h
  · have z : b.val=0 := le_antisymm (b.property.2.trans_eq h.symm) b.property.1
    simp [z]
  · exact div_mul_cancel₀ _ h.ne'

end Baxter.XYZ.Honeycomb.Bethe
