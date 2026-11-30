/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSpaces
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Filter SimpleGraph Real
open scoped Topology BigOperators
namespace Baxter.XYZ

private theorem whiteEnd_face {x y : ℕ} (u : Cell x y) (j : Fin 3) :
    whiteEnd (honeycombFace (u,true) j) = u := by
  rcases u with ⟨a,b⟩
  fin_cases j <;> simp [whiteEnd, honeycombFace, Matrix.cons_val]

/-- Every component left after deleting a matching contains a black cell. -/
theorem cycleCount_le_cells {x y : ℕ} [NeZero x] [NeZero y] (M : Matching x y) :
    cycleCount M ≤ x*y := by
  classical
  let G := complementGraph M
  let f (u : Cell x y) := G.connectedComponentMk (u,false)
  have onto : Function.Surjective f := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      rcases v with ⟨u, _ | _⟩
      · exact ⟨u,rfl⟩
      · obtain ⟨d,hd,honly⟩ := M.2 (u,true)
        have hex : ∃ j : Fin 3, honeycombFace (u,true) j ∉ M.val := by
          by_contra! h
          have h₀ := honly 0 (h 0)
          have h₁ := honly 1 (h 1)
          exact (by decide : (0 : Fin 3) ≠ 1) (h₀.trans h₁.symm)
        obtain ⟨j,hj⟩ := hex
        let e := honeycombFace (u,true) j
        have adj : G.Adj (e.1,false) (u,true) :=
          ⟨e,hj, Or.inl ⟨rfl, by rw [show whiteEnd e = u from whiteEnd_face u j]⟩⟩
        exact ⟨e.1, SimpleGraph.ConnectedComponent.sound adj.reachable⟩
  have h := Nat.card_le_card_of_surjective f onto
  simpa [cycleCount, G, Cell, Nat.card_prod, Nat.card_zmod] using h

theorem colouringCount_pos (x y : ℕ) [NeZero x] [NeZero y] :
    0 < Nat.card (Colouring x y) := by
  letI : Nonempty (Colouring x y) := ⟨⟨Prod.snd, fun _ _ _ he => he⟩⟩
  exact Nat.card_pos

/-- With the exact finite count, the ground-space dimension differs from the
labelled colouring count by at most a factor of the number of cells plus one. -/
theorem kagome_count_bounds (h : KagomeClassification) (x y : ℕ) [NeZero x] [NeZero y]
    (hx : 2 ≤ x) (hy : 2 ≤ y) (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    Nat.card (Colouring x y) ≤ Module.finrank ℂ (kagomeGround x y z) ∧
    Module.finrank ℂ (kagomeGround x y z) ≤ (x*y+1) * Nat.card (Colouring x y) := by
  classical
  obtain ⟨_, hd, hp⟩ := h x y hx hy z hz hz'
  have hc : (Nat.card (Colouring x y) : ℤ) = ∑ M : Matching x y, (2:ℤ)^cycleCount M := by
    exact_mod_cast hp
  have hupper : (∑ M : Matching x y, (cycleCount M : ℤ) * 2^cycleCount M) ≤
      ((x:ℤ)*y) * Nat.card (Colouring x y) := by
    rw [hc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro M _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cycleCount_le_cells M) (by positivity)
  have hnonneg : (0:ℤ) ≤ ∑ M : Matching x y, (cycleCount M : ℤ) * 2^cycleCount M := by positivity
  constructor
  · exact_mod_cast (show (Nat.card (Colouring x y) : ℤ) ≤
      (Module.finrank ℂ (kagomeGround x y z) : ℤ) by linarith only [hd,hupper])
  · exact_mod_cast (show (Module.finrank ℂ (kagomeGround x y z) : ℤ) ≤
      ((x:ℤ)*y+1)*Nat.card (Colouring x y) by linarith only [hd,hnonneg])

/-- The finite ground-space count bounds the discrepancy of the two logarithmic rates
by a term depending only on the number of primitive cells. -/
theorem log_count_discrepancy {m p d : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hl : p ≤ d) (hu : d ≤ (m+1)*p) :
    0 ≤ (log d - log p) / (3*m) ∧
    (log d - log p) / (3*m) ≤ log (m+1 : ℝ) / (3*m) := by
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have hdr : (0:ℝ) < d := by exact_mod_cast hp.trans_le hl
  have hur : (d:ℝ) ≤ (m+1 : ℝ)*p := by exact_mod_cast hu
  have h := Real.log_le_log hdr hur
  rw [Real.log_mul (by positivity) hpr.ne'] at h
  exact ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log hpr (by exact_mod_cast hl))) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

/-- A classical entropy per honeycomb vertex transfers to the entropy per kagome spin
on every sequence satisfying the finite counting bounds. -/
theorem kagome_entropy_of_counts {m p d : ℕ → ℕ} {s : ℝ}
    (hm : Tendsto m atTop atTop) (hp : ∀ n, 0 < p n)
    (hl : ∀ n, p n ≤ d n) (hu : ∀ n, d n ≤ (m n+1)*p n)
    (hs : Tendsto (fun n => log (p n) / (2*m n)) atTop (𝓝 s)) :
    Tendsto (fun n => log (d n) / (3*m n)) atTop (𝓝 ((2/3)*s)) := by
  have hmr : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hlog : Tendsto (fun u : ℝ => log u / u) atTop (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall (fun u (hu : id u = 0) =>
      by change u = 0 at hu; simp [hu]))).mp Real.isLittleO_log_id_atTop
  have hg : Tendsto (fun n => log (m n : ℝ) / (m n : ℝ)) atTop (𝓝 0) := hlog.comp hmr
  have hc := (tendsto_const_nhds (x := log 2)).div_atTop hmr
  have hdom : Tendsto (fun n => (log 2 / (m n : ℝ) + log (m n) / (m n : ℝ))/3)
      atTop (𝓝 0) := by simpa using (hc.add hg).div_const 3
  have hm' := hm.eventually (eventually_ge_atTop 1)
  have err : Tendsto (fun n => (log (d n) - log (p n)) / (3*m n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    · filter_upwards [hm'] with n hn
      exact (log_count_discrepancy hn (hp n) (hl n) (hu n)).1
    · filter_upwards [hm'] with n hn
      have hn' : (1:ℝ) ≤ m n := by exact_mod_cast hn
      have hlog' := Real.log_le_log (show 0 < (m n : ℝ)+1 by positivity)
        (show (m n : ℝ)+1 ≤ 2*m n by linarith)
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog'
      refine (log_count_discrepancy hn (hp n) (hl n) (hu n)).2.trans ?_
      calc log ((m n : ℝ)+1) / (3*m n) ≤ (log 2 + log (m n)) / (3*m n) :=
              div_le_div_of_nonneg_right hlog' (by positivity)
        _ = _ := by ring
  have htotal := err.add (hs.const_mul (2/3))
  apply (by simpa using htotal :
    Tendsto _ _ (𝓝 ((2/3)*s))).congr'
  filter_upwards [hm'] with n hn
  have hn' : (m n : ℝ) ≠ 0 := by exact_mod_cast (show m n ≠ 0 by omega)
  field_simp [hn']
  ring

/-- `s` is the classical entropy per honeycomb vertex. The two sizes may vary independently. -/
theorem kagome_entropy_of_classification (h : KagomeClassification) (x y : ℕ → ℕ)
    [∀ n, NeZero (x n)] [∀ n, NeZero (y n)]
    (hx : ∀ n, 2 ≤ x n) (hy : ∀ n, 2 ≤ y n) (z : ℝ) (hz : 0 < z) (hz' : z < 1)
    (hm : Tendsto (fun n => x n * y n) atTop atTop) (s : ℝ)
    (hs : Tendsto (fun n => log (Nat.card (Colouring (x n) (y n))) / (2*((x n*y n : ℕ):ℝ)))
      atTop (𝓝 s)) :
    Tendsto (fun n => log (Module.finrank ℂ (kagomeGround (x n) (y n) z)) /
      (3*((x n*y n : ℕ):ℝ))) atTop (𝓝 ((2/3)*s)) := by
  have hb (n : ℕ) := kagome_count_bounds h (x n) (y n) (hx n) (hy n) z hz hz'
  exact kagome_entropy_of_counts hm (fun n => colouringCount_pos (x n) (y n))
    (fun n => (hb n).1) (fun n => (hb n).2) hs

end Baxter.XYZ
