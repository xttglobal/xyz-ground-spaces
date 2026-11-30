/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeGlobalPhase
import Baxter.XYZKagomeNormalizationMarks

noncomputable section
namespace Baxter.XYZ.Collision

def collisionSingleton (z t : ℂ) := -(z+t^2)/(2*t)

private theorem affine_collision_iff (z t b : ℂ) (hz : z ≠ 0) :
    Phase z (slope b) (slope t) (slope t) ↔
      z*t^4+(z^2-3)*t^2+z = 0 ∧ b = collisionSingleton z t := by
  have HF : F z (slope b) (slope t) (slope t) = z+t^2+2*b*t := by simp [F,slope]; ring
  have HG : G z (slope b) (slope t) (slope t) = (1+z*t^2)*b+2*t := by simp [G,slope]; ring
  rw [Phase,HF,HG]
  constructor
  · rintro ⟨hf,hg⟩
    have ht : t ≠ 0 := by rintro rfl; simp [hz] at hf
    refine ⟨by linear_combination (1+z*t^2)*hf - 2*t*hg,?_⟩
    unfold collisionSingleton
    field_simp
    linear_combination hf
  · rintro ⟨h,rfl⟩
    have ht : t ≠ 0 := by rintro rfl; simp [hz] at h
    unfold collisionSingleton
    constructor <;> field_simp
    · ring
    · linear_combination -h

private theorem unequal_collision {z t b : ℂ} (hz : z ≠ 0) (h9 : z^2 ≠ 9)
    (h : Phase z (slope b) (slope t) (slope t)) : b ≠ t := by
  intro hbt
  subst b
  obtain ⟨hf,hg⟩ := h
  simp [F,G,slope] at hf hg
  have ht : t ≠ 0 := by rintro rfl; simp [hz] at hf
  have hh : t * (z*t^2+3) = 0 := by linear_combination hg
  have h₁ := (mul_eq_zero.mp hh).resolve_left ht
  apply h9
  linear_combination z*hf - 3*h₁

/-- All projective collision points in fixed colour order. Both rays are
finite, the two slopes differ, and each singleton slope comes from a unique
one of the four repeated slopes. -/
theorem projective_collision_points (z : ℝ) (hz : 0<z) (h1 : z<1) :
    ∃ a : Fin 4 → ℝ, Function.Injective a ∧
      Function.Injective (fun i => collisionSingleton z (a i)) ∧
      (∀ i, collisionSingleton z (a i) ≠ (a i:ℂ)) ∧
      ∀ A B : SpinRay, Phase z (sectionRay B) (sectionRay A) (sectionRay A) ↔
        ∃ i, A = some (a i:ℂ) ∧ B = some (collisionSingleton z (a i)) := by
  obtain ⟨a,ha,_,hr⟩ := four_repeated_slopes z hz h1
  have hzc : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hz2 : (z:ℂ)^2 ≠ 1 := by
    exact_mod_cast (show z^2 ≠ 1 by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0<1+z)])
  have hz9 : (z:ℂ)^2 ≠ 9 := by
    exact_mod_cast (show z^2 ≠ 9 by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0<1+z)])
  have hp (i : Fin 4) : Phase z (slope (collisionSingleton z (a i))) (slope (a i)) (slope (a i)) :=
    (affine_collision_iff _ _ _ hzc).mpr ⟨(hr _).mpr ⟨i,rfl⟩,rfl⟩
  have hn (v : ℂ) : slope v ≠ 0 := sectionRay_ne_zero (some v)
  refine ⟨a,ha,?_,fun i => unequal_collision hzc hz9 (hp i),?_⟩
  · intro i j he
    change collisionSingleton z (a i) = collisionSingleton z (a j) at he
    have hj := hp j
    rw [←he] at hj
    have h := phase_completion_roots z hz2 _ _ _ _ _ (hn _) (hn _) (hn _) (hn _) (hn _)
      (hp i) hj (slope (a i))
    apply ha
    simpa [spinorDet,slope,sub_eq_zero] using (h.mp (Or.inl (by simp [spinorDet,slope])))
  · intro A B
    cases A with
    | none =>
      cases B <;> simp [sectionRay,Phase,F,G,slope,hzc]
    | some t =>
      cases B with
      | none =>
        simp [sectionRay,Phase,F,G,slope]
        intro h
        have ht : t=0 := h
        simp [ht]
      | some b =>
        simp only [sectionRay,affine_collision_iff _ _ _ hzc,hr,Option.some.injEq]
        constructor
        · rintro ⟨⟨i,rfl⟩,rfl⟩
          exact ⟨i,rfl,rfl⟩
        · rintro ⟨i,rfl,rfl⟩
          exact ⟨⟨i,rfl⟩,rfl⟩

end Baxter.XYZ.Collision
