/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechColumns
import Baxter.XYZCechOrdinary

noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ}
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

private theorem sign_square (p : ℕ) : ((-1:ℂ)^p)*(-1)^p = 1 := by
  rw [← mul_pow]
  simp

theorem component_cycle {p : ℕ} {q : ℤ}
    (v : (physicalColumns e index z).C p) (hg : v ∈ (physicalColumns e index z).G p q)
    (hz : (physicalColumns e index z).V p v = 0) (S : Finset (Fin k)) :
    v S ∈ laurentCycles (spinTwist e index S) q := by
  refine ⟨(hg S).1,?_⟩
  have h := congrFun hz S
  change (-1:ℂ)^p • (laurentColumn _).D (v S) = 0 at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))

/-- Lift componentwise ordinary boundaries to one primitive in the physical
column. The vertical differential has the exterior-dependent sign. -/
theorem lift_components (p : ℕ) (q : ℤ)
    (v : (physicalColumns e index z).C p) (hg : v ∈ (physicalColumns e index z).G p q)
    (hb : ∀ S : Finset (Fin k), S.card = p → v S ∈ laurentBoundaries (spinTwist e index S) q) :
    (physicalColumns e index z).lifted p q v := by
  classical
  let K := physicalSubsetRows e index z
  have h (S : Finset (Fin k)) : ∃ b ∈ laurentGrade (spinTwist e index S) (q-1),
      (laurentColumn _).D b = v S ∧ (S.card ≠ p → b = 0) := by
    by_cases hs : S.card = p
    · obtain ⟨b,hh,he⟩ := hb S hs
      exact ⟨b,hh,he,fun hn => False.elim (hn hs)⟩
    · exact ⟨0,Submodule.zero_mem _,by simp [(hg S).2 hs],fun _ => rfl⟩
  choose b hgr he hzero using h
  let a : K.family := fun s => (-1:ℂ)^p • b s
  have ha : a ∈ (physicalColumns e index z).G p (q-1) := by
    intro S
    exact ⟨Submodule.smul_mem _ _ (hgr S),fun hs => by simp [a,hzero S hs]⟩
  refine ⟨a,ha,0,Submodule.zero_mem _,map_zero _,?_⟩
  rw [map_zero,add_zero]
  funext s
  change v s = (-1:ℂ)^p • (laurentColumn _).D ((-1:ℂ)^p • b s)
  rw [map_smul,smul_smul,sign_square,one_smul,he]

/-- An explicit horizontal preimage of the ordinary coefficients lifts
to an equality of total representatives. -/
theorem lifted_after_row (p : ℕ) (q : ℤ) (v : (physicalColumns e index z).C p)
    (hg : v ∈ (physicalColumns e index z).G p q)
    (c : (physicalColumns e index z).C (p+1)) (gc : c ∈ (physicalColumns e index z).G (p+1) q)
    (zc : (physicalColumns e index z).V (p+1) c = 0)
    (hb : ∀ S : Finset (Fin k), S.card = p →
      v S - (physicalSubsetRows e index z).boundary c S ∈ laurentBoundaries (spinTwist e index S) q) :
    (physicalColumns e index z).lifted p q v := by
  let T := physicalColumns e index z
  obtain ⟨a,ha,b,hb',hz,he⟩ := lift_components e index z p q (v-T.H p c)
    (Submodule.sub_mem _ hg (T.gh p q _ gc)) hb
  exact ⟨a,ha,b+c,Submodule.add_mem _ hb' gc,by rw [map_add,hz,zc,zero_add],by
    rw [map_add,← add_assoc,← he,sub_add_cancel]⟩

theorem single_cycle (p : ℕ) (q : ℤ) (S : Finset (Fin k)) (hs : S.card = p)
    (b : laurentCycles (spinTwist e index S) q) :
    Pi.single S b.val ∈ (physicalColumns e index z).G p q ∧
      (physicalColumns e index z).V p (Pi.single S b.val) = 0 := by
  classical
  constructor
  · intro U
    by_cases h : U=S
    · subst U
      exact ⟨by simpa using b.property.1, fun hn => False.elim (hn hs)⟩
    · simp [Pi.single_eq_of_ne h]
  · funext U
    change (-1:ℂ)^p • (laurentColumn _).D ((Pi.single S b.val : (physicalSubsetRows e index z).family) U) = 0
    by_cases h : U=S
    · subst U; simp [show (laurentColumn _).D b.val = 0 from b.property.2]
    · simp [Pi.single_eq_of_ne h]

end Baxter.XYZ.Cech
