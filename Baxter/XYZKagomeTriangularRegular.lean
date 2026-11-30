/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRegularKoszul
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.Ideal

/-! Regularity of successive pivot-coordinate equations at a
localization, when the designated highest coefficient is a unit there. -/
noncomputable section
namespace Baxter.XYZ.LocalKoszul
open Polynomial

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]

/-- Keeping a fixed upper degree works even when the designated
coefficient becomes a zero divisor in a preceding quotient. -/
private theorem annihilated_by_power (g : A[X]) (m : ℕ) (hg : g.natDegree≤m) (r : A[X])
    (h : g*r=0) : ∃ N : ℕ,C (g.coeff m)^N*r=0 := by
  let d := g.coeff m
  have step (N : ℕ) : ∀ p : A[X],(∀ j,N≤j → p.coeff j=0) → g*p=0 → C d^N*p=0 := by
    induction N with
    | zero =>
      intro p hp _
      have z : p=0 := Polynomial.ext (fun j => (hp j (Nat.zero_le _)).trans (coeff_zero _).symm)
      rw [z,mul_zero]
    | succ N ih =>
      intro p hp zero
      have deg : p.natDegree≤N := natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => hp j hj)
      have top : d*p.coeff N=0 := by
        have eq := coeff_mul_add_eq_of_natDegree_le hg deg
        rw [zero,coeff_zero] at eq
        exact eq.symm
      have bd (j) (hj : N≤j) : (C d*p).coeff j=0 := by
        rw [coeff_C_mul]
        rcases hj.eq_or_lt with rfl|hj
        · exact top
        · rw [hp j hj,mul_zero]
      have zg : g*(C d*p)=0 := by rw [mul_left_comm,zero,mul_zero]
      rw [pow_succ,mul_assoc]
      exact ih _ bd zg
  exact ⟨r.natDegree+1,step _ r (fun j hj => coeff_eq_zero_of_natDegree_lt hj) h⟩

theorem pivot_saturation (I : Ideal A) (g p : A[X]) (m : ℕ) (hg : g.natDegree≤m) (h : g*p∈I.map C) :
    ∃ N : ℕ,(C (g.coeff m))^N*p ∈ I.map C := by
  let q := Ideal.Quotient.mk I
  have ker : RingHom.ker (Polynomial.mapRingHom q)=I.map C := by rw [Polynomial.ker_mapRingHom,Ideal.mk_ker]
  rw [←ker,RingHom.mem_ker,map_mul] at h
  obtain ⟨N,hn⟩ := annihilated_by_power (g.map q) m (g.natDegree_map_le.trans hg) (p.map q) h
  refine ⟨N,?_⟩
  rw [←ker,RingHom.mem_ker,map_mul,map_pow,Polynomial.coe_mapRingHom,map_C]
  simpa only [coeff_map] using hn

/-- A polynomial pivot with an invertible leading coefficient is regular
modulo all preceding equations independent of that pivot coordinate. -/
theorem localized_pivot_regular (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (E : R ≃+* A[X]) (J : Ideal R) (I : Ideal A) (hJ : J.map E.toRingHom=I.map C)
    (r : R) (m : ℕ) (deg : (E r).natDegree≤m) (inv : E.symm (C ((E r).coeff m))∈M)
    (p : S) (h : algebraMap R S r*p∈J.map (algebraMap R S)) : p∈J.map (algebraMap R S) := by
  obtain ⟨⟨v,s⟩,rfl⟩ := IsLocalization.mk'_surjective M p
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul,IsLocalization.mk'_mem_map_algebraMap_iff] at h
  rw [IsLocalization.mk'_mem_map_algebraMap_iff]
  obtain ⟨t,ht,mem⟩ := h
  have h' : r*(t*v)∈J := by simpa only [mul_left_comm r t v] using mem
  have H := Ideal.mem_map_of_mem E.toRingHom h'
  change E (r*(t*v))∈J.map E.toRingHom at H
  rw [hJ,map_mul] at H
  obtain ⟨N,hN⟩ := pivot_saturation I _ _ m deg H
  let d := E.symm (C ((E r).coeff m))
  refine ⟨d^N*t,M.mul_mem (M.pow_mem inv N) ht,?_⟩
  apply (Ideal.apply_mem_of_equiv_iff (I:=J) (f:=E)).mp
  change E (d^N*t*v)∈J.map E.toRingHom
  rw [hJ]
  simpa only [map_mul,map_pow,d,E.apply_symm_apply,mul_assoc] using hN

end Baxter.XYZ.LocalKoszul
