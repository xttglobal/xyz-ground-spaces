/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechCriticalPair

/-! The edge surjection from the physical column of the
finite Čech--Koszul complex. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

private theorem nonuniform_exact (U : Finset (Fin k)) (hu : U.card = n) (hh : ¬uniformSubset index U)
    (v : laurentCycles (spinTwist e index U) n) : v.val ∈ laurentBoundaries _ n := by
  apply (ordinary_kernel _ _ v).mp
  apply Subtype.ext
  ext m
  apply cubeExtract_eq_zero _ n (v.val m) (v.property.1 m)
  intro h
  exact hh (uniform_of_diagonal e index U m (by simpa [hu] using h))

private theorem single_lift (hx : 2 ≤ x) (hy : 2 ≤ y) (S : Finset (Fin k)) (hs : S.card = n)
    (v : laurentCycles (spinTwist e index S) n) :
    (physicalColumns e index z).lifted n n (Pi.single S v.val) := by
  classical
  let K := physicalSubsetRows e index z
  let P := physicalColumns e index z
  let w : P.C n := Pi.single S v.val
  obtain ⟨hg,hz⟩ := single_cycle e index z n n S hs v
  by_cases h : uniformSubset index S
  · have hn : S.card ≠ 0 := by rw [hs,spin_count e]; positivity
    obtain ⟨T,b,hcard,ht⟩ := uniform_single_source e index z hx hy S h hn v
    let c : K.family := Pi.single T b.val
    obtain ⟨gc,zc⟩ := single_cycle e index z (n+1) n T (by omega) b
    apply lifted_after_row e index z n n w hg c gc zc
    intro U hu
    have hu' : w - P.H n c ∈ P.G n n := Submodule.sub_mem _ hg (P.gh n n _ gc)
    have hz' : P.V n w = 0 := hz
    have zc' : P.V (n+1) c = 0 := zc
    have hc : P.V n (w-P.H n c)=0 := by rw [map_sub,P.vh,hz',zc',map_zero,neg_zero,sub_zero]
    let diff : laurentCycles (spinTwist e index U) n :=
      ⟨w U - K.boundary c U, component_cycle e index z _ hu' hc U⟩
    by_cases hh : uniformSubset index U
    · apply (topSample_exact _ diff).mp
      change topSample _ (w U - K.boundary c U) = 0
      rw [map_sub,sub_eq_zero]
      exact (ht U hh).symm
    · exact nonuniform_exact e index U hu hh diff
  · apply lift_components e index z n n w hg
    intro U hu
    by_cases he : U=S
    · subst U
      simpa [w] using nonuniform_exact e index S hs h v
    · simp [w,Pi.single_eq_of_ne he]

omit [NeZero x] [NeZero y] in
theorem sum_component_lifts (p : ℕ) (q : ℤ)
    (hl : ∀ S : Finset (Fin k), S.card = p → ∀ u : laurentCycles (spinTwist e index S) q,
      (physicalColumns e index z).lifted p q (Pi.single S u.val))
    (v : (physicalColumns e index z).C p) (hg : v ∈ (physicalColumns e index z).G p q)
    (hz : (physicalColumns e index z).V p v = 0) : (physicalColumns e index z).lifted p q v := by
  classical
  let K := physicalSubsetRows e index z
  let P := physicalColumns e index z
  have hS (S : Finset (Fin k)) : P.lifted p q (Pi.single S (v S)) := by
    by_cases h : S.card=p
    · exact hl S h ⟨v S,component_cycle e index z v hg hz S⟩
    · rw [(hg S).2 h,Pi.single_zero]
      exact P.lifted_zero _ _
  have hsum (A : Finset (Finset (Fin k))) : P.lifted p q (∑ S ∈ A, Pi.single S (v S)) := by
    induction A using Finset.induction_on with
    | empty => simpa using P.lifted_zero p q
    | insert s A hs ih => simpa [Finset.sum_insert hs] using P.lifted_add (hS s) ih
  have he : (∑ S : Finset (Fin k), (Pi.single S (v S) : K.family)) = v := by
    funext s
    rw [Finset.sum_apply,Finset.sum_eq_single s]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  exact he ▸ hsum Finset.univ

/-- The first-page inter-column maps eliminate both all-single/high-black
and all-high-white sectors of exterior degree n, where n is the number of spins. -/
theorem critical_lift (hx : 2 ≤ x) (hy : 2 ≤ y) (v : (physicalColumns e index z).C n)
    (hg : v ∈ (physicalColumns e index z).G n n) (hz : (physicalColumns e index z).V n v = 0) :
    (physicalColumns e index z).lifted n n v := by
  exact sum_component_lifts e index z n n (single_lift e index z hx hy) v hg hz

/-- Every homogeneous degree-zero total cocycle differs from a cocycle in
the physical exterior column by a homogeneous total boundary. -/
theorem physical_edge_surjective (hx : 2 ≤ x) (hy : 2 ≤ y)
    (v : (physicalColumns e index z).Cochain)
    (hg : (physicalColumns e index z).grade 0 v) (hz : (physicalColumns e index z).D v = 0) :
    ∃ a : (physicalColumns e index z).Cochain, (physicalColumns e index z).grade (-1) a ∧
      (physicalColumns e index z).bounded (k+1) a ∧
      (physicalColumns e index z).bounded 0 (v-(physicalColumns e index z).D a) ∧
      (physicalColumns e index z).D (v-(physicalColumns e index z).D a) = 0 := by
  apply Columns.edge_surjective _ _ k v hg _ hz
  · intro p hp w gw zw
    by_cases h : p = n
    · subst p
      exact critical_lift e index z hx hy w gw zw
    · exact ordinary_lift_noncritical e index z p hp.ne' (by simpa [← spin_count e] using h) w gw zw
  · intro p hp
    funext S
    have h := Finset.card_le_univ S
    simp only [Fintype.card_fin] at h
    exact ((hg p) S).2 (by omega)

end Baxter.XYZ.Cech
