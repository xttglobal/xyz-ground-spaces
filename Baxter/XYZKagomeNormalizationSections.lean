/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationArc
import Baxter.XYZKagomeNormalizationMoments
import Baxter.XYZKagomeNormalizationComponents

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision

abbrev Mark := Fin 3 × Fin 4

def markedCoords {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i)) (p : Mark) (k : Fin 3) : Disc :=
  if k=p.1 then (A p.2).singleton else if k=p.1+1 then (A p.2).center+PowerSeries.X
  else (A p.2).center-PowerSeries.X

theorem marked_constant {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i)) (p : Mark) (k : Fin 3) :
    PowerSeries.constantCoeff (markedCoords A p k) =
      if k=p.1 then PowerSeries.constantCoeff (A p.2).singleton else a p.2 := by
  by_cases h : k=p.1 <;> by_cases h' : k=p.1+1 <;> simp [markedCoords,h,h',(A p.2).center_at_zero]

private def guard (j : Fin 3) : Poly := difference j (j+1) * difference j (j+2)

private def tags (a : Fin 4 → ℂ) (p : Mark) : Poly :=
  ∏ t ∈ Finset.univ.erase p.2, (MvPolynomial.X (p.1+1) - MvPolynomial.C (a t))

private theorem raw_bound (a : Fin 4 → ℂ) (p : Mark) : Bounded 4 (guard p.1 * tags a p) := by
  intro i
  have ht : (tags a p).degreeOf i ≤ if i=p.1+1 then 3 else 0 := by
    apply (MvPolynomial.degreeOf_prod_le _ _ _).trans
    have h (t : Fin 4) : ((MvPolynomial.X (p.1+1)-MvPolynomial.C (a t) : Poly)).degreeOf i ≤
        if i=p.1+1 then 1 else 0 := by
      apply (MvPolynomial.degreeOf_sub_le _ _ _).trans
      simp [MvPolynomial.degreeOf_X]
    apply (Finset.sum_le_sum fun t _ => h t).trans
    by_cases h' : i=p.1+1 <;> simp [h',Finset.card_erase_of_mem]
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
  apply (add_le_add (MvPolynomial.degreeOf_mul_le _ _ _) ht).trans
  apply (add_le_add_left (add_le_add (diff_degree _ _ _) (diff_degree _ _ _)) _).trans
  obtain ⟨j,r⟩ := p
  dsimp only
  exact (by decide : ∀ i j : Fin 3, (if i=j ∨ i=j+1 then 1 else 0) +
    (if i=j ∨ i=j+2 then 1 else 0) + (if i=j+1 then 3 else 0) ≤ 4) i j

private theorem value_guard {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i)) (q : Mark) (j : Fin 3) :
    PowerSeries.constantCoeff (expansion (markedCoords A q) (guard j)) =
      if q.1=j then (PowerSeries.constantCoeff (A q.2).singleton-a q.2)^2 else 0 := by
  rcases q with ⟨k,t⟩
  fin_cases j <;> fin_cases k <;> simp (config := {decide := true}) [expansion,guard,difference,marked_constant,pow_two]

private def scale {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i)) (r : Fin 4) : ℂ :=
  (PowerSeries.constantCoeff (A r).singleton-a r)^2 *
    ∏ t ∈ Finset.univ.erase r, (a r-a t)

private theorem scale_ne_zero {z : ℂ} {a : Fin 4 → ℂ} (ha : Function.Injective a) (A : ∀ i, Arc z (a i))
    (r : Fin 4) : scale A r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (A r).distinct))
    (Finset.prod_ne_zero_iff.mpr fun _ ht => sub_ne_zero.mpr fun h => (Finset.mem_erase.mp ht).1 (ha h).symm)

private def selector {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i)) (p : Mark) : Poly :=
  MvPolynomial.C (scale A p.2)⁻¹ * (guard p.1 * tags a p)

private theorem selector_value {z : ℂ} {a : Fin 4 → ℂ} (ha : Function.Injective a) (A : ∀ i, Arc z (a i))
    (p q : Mark) : PowerSeries.constantCoeff (expansion (markedCoords A q) (selector A p)) =
      if p=q then 1 else 0 := by
  simp only [selector,map_mul, value_guard]
  by_cases h : q.1=p.1
  · have h' : p.1+1 ≠ q.1 := by rw [h]; exact (by decide : ∀ j : Fin 3, j+1≠j) _
    have he : PowerSeries.constantCoeff (expansion (markedCoords A q) (tags a p)) =
        ∏ t ∈ Finset.univ.erase p.2, (a q.2-a t) := by simp [tags,expansion,marked_constant,h']
    rw [he,if_pos h]
    by_cases ht : q.2=p.2
    · have hp : p=q := Prod.ext h.symm ht.symm
      subst q
      rw [if_pos rfl]
      have heC : PowerSeries.constantCoeff (expansion (markedCoords A p) (MvPolynomial.C (scale A p.2)⁻¹)) =
          (scale A p.2)⁻¹ := by simp [expansion]
      rw [heC]
      exact inv_mul_cancel₀ (scale_ne_zero ha A p.2)
    · have hh : q.2 ∈ Finset.univ.erase p.2 := Finset.mem_erase.mpr ⟨ht,Finset.mem_univ _⟩
      rw [Finset.prod_eq_zero hh (by simp)]
      simp [show p ≠ q from fun e => ht (congrArg Prod.snd e.symm)]
  · simp [h,show p ≠ q from fun e => h (congrArg Prod.fst e.symm)]

private def unitFactor {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i)) (p : Mark) : Disc :=
  let t := (A p.2).singleton
  let u := (A p.2).center
  2 * (t-(u+PowerSeries.X)) * ((u-PowerSeries.X)-t)

theorem marked_vandermonde {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i)) (p : Mark) :
    expansion (markedCoords A p) vandermonde = PowerSeries.X * unitFactor A p := by
  obtain ⟨j,r⟩ := p
  fin_cases j <;> simp (config := {decide := true}) [vandermonde,difference,expansion,markedCoords,unitFactor] <;> ring

/-- On every normalized component physical tridegree-m polynomials
interpolate arbitrary prescribed jets up to the required cycle cutoff. -/
theorem marked_jet_interpolation {z : ℂ} {a : Fin 4 → ℂ} (ha : Function.Injective a)
    (A : ∀ i, Arc z (a i)) (r m : ℕ) (hm : 2*r+2 ≤ m) (jets : Mark → ℕ → ℂ) :
    ∃ f : Poly, Bounded m f ∧ ∀ p i, i < r →
      PowerSeries.coeff i (expansion (markedCoords A p) f) = jets p i := by
  obtain ⟨f,hf,h⟩ := polynomial_jet_interpolation (markedCoords A) (selector A)
    (fun p i => (MvPolynomial.degreeOf_mul_le _ _ _).trans (by simpa using raw_bound a p i))
    (fun p q => by rw [selector_value ha A]; by_cases h : p=q <;> simp [h]) (unitFactor A) (fun p => by
      simp [unitFactor,map_ofNat,(A p.2).center_at_zero,sub_ne_zero.mpr (A p.2).distinct,
        sub_ne_zero.mpr (A p.2).distinct.symm]) (marked_vandermonde A) r jets
  exact ⟨f,fun i => (hf i).trans hm,h⟩

theorem marked_phase {z : ℂ} {a : Fin 4 → ℂ} (A : ∀ i, Arc z (a i)) (p : Mark) :
    formalPhase z (markedCoords A p) := by
  obtain ⟨j,r⟩ := p
  have F := (A r).first
  have G := (A r).second
  fin_cases j <;> constructor <;> simp (config := {decide := true}) [markedCoords] <;> first | linear_combination F | linear_combination G

/-- The physical coupling produces the four marked slopes and a
solution of both formal phase equations at every marked point. -/
theorem physical_arcs (z : ℝ) (hz : 0 < z) (h1 : z < 1) :
    ∃ a : Fin 4 → ℂ, Function.Injective a ∧ Nonempty (∀ i, Arc z (a i)) := by
  obtain ⟨v,hv,he,_⟩ := four_repeated_slopes z hz h1
  exact ⟨fun i => (v i:ℂ),Complex.ofReal_injective.comp hv,
    ⟨fun i => Classical.choice (has_arc z hz h1 _ (he i))⟩⟩

end Baxter.XYZ.Collision
