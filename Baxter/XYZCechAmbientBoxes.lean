/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechAmbientProfile
import Baxter.XYZCechHarmonic

noncomputable section
namespace Baxter.XYZ.Cech

theorem harmonicAt_ofFn {n : ℕ} (axes : Fin n → Axis) (q : ℤ) :
    harmonicAt (List.ofFn axes) q ↔
      (∀ i, (axes i).overlaps ∨ (axes i).missing) ∧
        q = ∑ i, if (axes i).missing then (1:ℤ) else 0 := by
  induction n generalizing q with
  | zero => simp [harmonicAt]
  | succ n ih =>
    rw [List.ofFn_succ,harmonicAt,ih,ih,Fin.forall_fin_succ,Fin.sum_univ_succ]
    by_cases h₀ : (axes 0).overlaps
    · have h₁ : ¬(axes 0).missing := fun h => (not_le.mpr h.1) h₀.1
      simp [h₀,h₁]
    · by_cases h₁ : (axes 0).missing
      · simp only [h₀,h₁,if_true,false_and,false_or,true_and]
        constructor
        · rintro ⟨ha,hq⟩
          exact ⟨ha,by omega⟩
        · rintro ⟨ha,hq⟩
          exact ⟨ha,by omega⟩
      · simp [h₀,h₁]

variable {x y : ℕ} [NeZero x] [NeZero y] {n : ℕ}

/-- A concrete ordered Laurent-exponent component of the ambient Koszul
column selected by the black and white exterior occupations. -/
def spinAxis (e : Fin n ≃ Edge x y) (B W : Occupation x y) (k : Fin n → ℤ) (i : Fin n) : Axis :=
  ⟨1 - (edgeLoad B W (e i) : ℤ),k i⟩

theorem harmonic_spin_box (e : Fin n ≃ Edge x y) (B W : Occupation x y)
    (k : Fin n → ℤ) (q : ℤ) (h : harmonicAt (List.ofFn (spinAxis e B W k)) q) :
    ambientAdmissible B W ∧ q = harmonicDegree B W := by
  obtain ⟨haxis,hq⟩ := (harmonicAt_ofFn _ _).mp h
  have ha (i : Fin n) : edgeLoad B W (e i) ≠ 2 := by
    have hh := haxis i
    simp only [spinAxis,Axis.overlaps,Axis.missing] at hh
    omega
  refine ⟨fun j => e.apply_symm_apply j ▸ ha (e.symm j),?_⟩
  have hm (i) : (spinAxis e B W k i).missing ↔ 3 ≤ edgeLoad B W (e i) := by
    have hh := haxis i
    simp only [spinAxis,Axis.overlaps,Axis.missing] at hh ⊢
    omega
  rw [hq]
  simp only [harmonicDegree,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,hm]
  exact Equiv.sum_comp e (fun j => if 3 ≤ edgeLoad B W j then (1:ℤ) else 0)

/-- On a nonzero ordinary cohomology summand the cubical degree
determines the physical exterior support, including both high-diagonal
profiles of the joint black and white Koszul complex. -/
theorem diagonal_spin_support (e : Fin n ≃ Edge x y) (B W : Occupation x y)
    (k : Fin n → ℤ) (v : (monomialCube (List.ofFn (spinAxis e B W k))).space)
    (hv : v ∈ cubeGrade _ (exteriorDegree B W))
    (hc : (monomialCube _).D v = 0)
    (hn : ¬ ∃ b ∈ cubeGrade _ ((exteriorDegree B W:ℤ)-1), (monomialCube _).D b = v) :
    ∃ s : Fin 3, (∀ u, B u = s) ∧ ∀ u, W u = -s := by
  by_contra h
  apply hn
  apply cube_boundary_off_harmonic _ _ v hv hc
  intro hh
  obtain ⟨ha,hq⟩ := harmonic_spin_box e B W k _ hh
  exact h ((ambient_degree_zero B W ha).mp (by exact_mod_cast hq))

theorem incoming_spin_support (hx : 2 ≤ x) (hy : 2 ≤ y)
    (e : Fin n ≃ Edge x y) (B W : Occupation x y)
    (k : Fin n → ℤ) (v : (monomialCube (List.ofFn (spinAxis e B W k))).space)
    (hv : v ∈ cubeGrade _ ((exteriorDegree B W:ℤ)-1))
    (hc : (monomialCube _).D v = 0)
    (hn : ¬ ∃ b ∈ cubeGrade _ ((exteriorDegree B W:ℤ)-1-1), (monomialCube _).D b = v) :
    ∃ s : Fin 3,
      (∃ u, B u ≠ s ∧ (∀ t ≠ u, B t = s) ∧ ∀ t, W t = -s) ∨
      (∃ u, W u ≠ -s ∧ (∀ t ≠ u, W t = -s) ∧ ∀ t, B t = s) := by
  by_contra h
  apply hn
  apply cube_boundary_off_harmonic _ _ v hv hc
  intro hh
  obtain ⟨ha,hq⟩ := harmonic_spin_box e B W k _ hh
  exact h (ambient_minus_one B W hx hy ha (by omega))

end Baxter.XYZ.Cech
