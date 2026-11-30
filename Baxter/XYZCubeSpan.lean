/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPhaseMoments

noncomputable section
namespace Baxter.XYZ

private def cycle {n : ℕ} : (Box n → ℂ) →ₗ[ℂ] (Box n → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun j => (j.2.1,j.2.2,j.1)

private theorem cycle_mem {z : ℂ} {n : ℕ} {w : Box n → ℂ} (hw : w ∈ affineSpan z n) :
    cycle w ∈ affineSpan z n := by
  have h : affineSpan z n ≤ (affineSpan z n).comap cycle := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,t,⟨hf,hg⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨t,x,y,⟨by linear_combination hf, by linear_combination hg⟩,?_⟩
    funext j
    dsimp [cycle, affineMoments]
    ring
  exact h hw

private def turns {n : ℕ} (w : Box n → ℂ) (d : Fin 3) : Box n → ℂ := ![w,cycle w,cycle (cycle w)] d

private theorem turns_mem {n : ℕ} {z : ℂ} {w : Box n → ℂ} (hw : w ∈ affineSpan z n) (d : Fin 3) :
    turns w d ∈ affineSpan z n := by
  fin_cases d
  · exact hw
  · exact cycle_mem hw
  · exact cycle_mem (cycle_mem hw)

private def branchVec (z : ℝ) (n : ℕ) (s : ℝ) := atBoundary n 0 (s*boundarySlope z) (-(s*boundarySlope z))

private def pairVec (z : ℝ) (n : ℕ) (side : Bool) : Box n → ℂ :=
  if side then branchVec z n 1 - branchVec z n (-1) else branchVec z n 1 + branchVec z n (-1)

private theorem pair_mem (z : ℝ) (hz : 0 < z) (n : ℕ) (s : Bool) (d : Fin 3) :
    turns (pairVec z n s) d ∈ affineSpan (z:ℂ) n := by
  apply turns_mem
  have h1 := boundary_mem z hz n 1 (by norm_num)
  have h2 := boundary_mem z hz n (-1) (by norm_num)
  cases s
  · exact (affineSpan (z:ℂ) n).add_mem h1 h2
  · exact (affineSpan (z:ℂ) n).sub_mem h1 h2

private theorem truncate_pair (z : ℝ) (n : ℕ) (s : Bool) (d : Fin 3) :
    truncate n (turns (pairVec z (n+1) s) d) = 0 := by
  funext ⟨i,j,k⟩
  have hi : n+1-i.val ≠ 0 := by omega
  have hj : n+1-j.val ≠ 0 := by omega
  have hk : n+1-k.val ≠ 0 := by omega
  fin_cases d <;> cases s <;> simp [truncate, turns, pairVec, branchVec, cycle, atBoundary,
    Matrix.cons_val, hi,hj,hk]

private def probe (n : ℕ) (j : Fin 3 × Bool) : Box n :=
  let q := j.2.toNat
  ![indexBox n n 0 q,indexBox n q n 0,indexBox n 0 q n] j.1

private theorem probe_pair (z : ℝ) (n : ℕ) (hn : 2 ≤ n) (i j : Fin 3 × Bool) :
    turns (pairVec z n i.2) i.1 (probe n j) =
      if i = j then (if i.2 then -2*(boundarySlope z : ℂ) else 2) else 0 := by
  rcases i with ⟨d,s⟩
  rcases j with ⟨d',s'⟩
  have h1 : 1 % (n+1) = 1 := Nat.mod_eq_of_lt (by omega)
  have hn0 : n ≠ 0 := by omega
  have hn1 : n-1 ≠ 0 := by omega
  fin_cases d <;> fin_cases d' <;> cases s <;> cases s' <;>
    norm_num [turns, cycle, pairVec, probe, branchVec, atBoundary, indexBox, Matrix.cons_val,
      h1, Nat.mod_eq_of_lt (show n<n+1 by omega), hn0, hn1] <;> ring

private theorem independent_by_evaluation {U : Type*} [AddCommGroup U] [Module ℂ U]
    {I : Type*} [Fintype I] [DecidableEq I] (vectors : I → U) (evaluate : I → U →ₗ[ℂ] ℂ)
    (a : I → ℂ) (ha : ∀ i, a i ≠ 0)
    (h : ∀ i j, evaluate j (vectors i) = if i = j then a i else 0) :
    LinearIndependent ℂ vectors := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  have e := congrArg (evaluate j) hg
  simpa [map_sum, h, mul_ite, ha] using e

private def baseVec (z : ℝ) (s : Bool) : Box 1 → ℂ :=
  if s then affineMoments 1 0 (Real.sqrt z) (-Real.sqrt z) +
      affineMoments 1 0 (-Real.sqrt z) (Real.sqrt z)
  else pairVec z 1 false

private theorem base_mem (z : ℝ) (hz : 0 < z) (s : Bool) (d : Fin 3) :
    turns (baseVec z s) d ∈ affineSpan (z:ℂ) 1 := by
  cases s
  · exact pair_mem z hz 1 false d
  apply turns_mem
  apply (affineSpan (z:ℂ) 1).add_mem <;> apply Submodule.subset_span
  · exact ⟨_,_,_,(affine_phase_iff _ _ _ _).mp (phase_exists z hz.le),rfl⟩
  · have hs : ((Real.sqrt z:ℝ):ℂ)^2 = z := by exact_mod_cast Real.sq_sqrt hz.le
    refine ⟨_,_,_,⟨?_,?_⟩,rfl⟩
    · linear_combination -hs
    · ring

private def baseProbe (j : Fin 3 × Bool) : Box 1 :=
  let a := j.2.toNat
  let b := (!j.2).toNat
  ![indexBox 1 b a a,indexBox 1 a b a,indexBox 1 a a b] j.1

private theorem probe_base (z : ℝ) (hz : 0 < z) (i j : Fin 3 × Bool) :
    turns (baseVec z i.2) i.1 (baseProbe j) =
      if i = j then (if i.2 then -2*(z:ℂ) else 2) else 0 := by
  have hs : ((Real.sqrt z:ℝ):ℂ)^2 = z := by exact_mod_cast Real.sq_sqrt hz.le
  rcases i with ⟨d,s⟩
  rcases j with ⟨d',s'⟩
  fin_cases d <;> fin_cases d' <;> cases s <;> cases s' <;>
    norm_num [turns, cycle, baseVec, baseProbe, pairVec, branchVec, atBoundary, affineMoments,
      indexBox, Matrix.cons_val, ← sq, hs] <;> ring_nf

private theorem base_bound (z : ℝ) (hz : 0 < z) : 6 ≤ Module.finrank ℂ (affineSpan (z:ℂ) 1) := by
  let U := affineSpan (z:ℂ) 1
  let vs (i : Fin 3 × Bool) : U := ⟨_,base_mem z hz i.2 i.1⟩
  let ev (j : Fin 3 × Bool) : U →ₗ[ℂ] ℂ := (LinearMap.proj (baseProbe j)).comp U.subtype
  have hz' : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have H := independent_by_evaluation vs ev (fun i => if i.2 then -2*(z:ℂ) else 2)
    (by rintro ⟨i,b⟩; cases b <;> simp [hz']) (probe_base z hz)
  simpa using H.fintype_card_le_finrank

private theorem step_bound (z : ℝ) (hz : 0 < z) (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℂ (affineSpan (z:ℂ) n) + 6 ≤ Module.finrank ℂ (affineSpan (z:ℂ) (n+1)) := by
  let U := affineSpan (z:ℂ) (n+1)
  let T := (truncate n).comp U.subtype
  have hr : LinearMap.range T = affineSpan (z:ℂ) n := by
    rw [← truncate_span]
    exact LinearMap.range_comp _ _ |>.trans (by rw [Submodule.range_subtype])
  let vs (i : Fin 3 × Bool) : LinearMap.ker T :=
    ⟨⟨_,pair_mem z hz (n+1) i.2 i.1⟩, truncate_pair z n i.2 i.1⟩
  let ev (j : Fin 3 × Bool) : LinearMap.ker T →ₗ[ℂ] ℂ :=
    ((LinearMap.proj (probe (n+1) j)).comp U.subtype).comp (LinearMap.ker T).subtype
  have hs : (boundarySlope z:ℂ) ≠ 0 := by
    exact_mod_cast (show boundarySlope z ≠ 0 from
      (div_pos (Real.sqrt_pos.2 (by positivity)) (by positivity)).ne')
  have H := independent_by_evaluation vs ev (fun i => if i.2 then -2*(boundarySlope z:ℂ) else 2)
    (by rintro ⟨i,b⟩; cases b <;> simp [hs]) (probe_pair z (n+1) (by omega))
  have hd : 6 ≤ Module.finrank ℂ (LinearMap.ker T) := by simpa using H.fintype_card_le_finrank
  have formula := T.finrank_range_add_finrank_ker
  rw [hr] at formula
  exact formula ▸ Nat.add_le_add_left hd _

/-- Complete symmetric three-spin kernel in the down-count basis, for every
positive spin and smooth real coupling. Affine coherent products already span. -/
theorem symmetric_cube_classification (z : ℝ) (hz : 0 < z) (n : ℕ) (hn : 0 < n) :
    cubeSpace z n = affineSpan (z:ℂ) n ∧ Module.finrank ℂ (cubeSpace z n) = 6*n := by
  have hl : 6*n ≤ Module.finrank ℂ (affineSpan (z:ℂ) n) := by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl|hm
      · simpa using base_bound z hz
      · have := step_bound z hz m hm
        have := ih hm
        omega
  have hu := cube_dimension_le (z:ℂ) (by exact_mod_cast hz.ne') n hn
  have hle := affine_le_cubeSpace (z:ℂ) n
  have hm := Submodule.finrank_mono hle
  exact ⟨(Submodule.eq_of_le_of_finrank_le hle (by omega)).symm, by omega⟩

end Baxter.XYZ
