/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeGlobalPhase

/-! Two affine product charts suffice for the entire colouring scheme. -/
noncomputable section
namespace Baxter.XYZ

private theorem no_zero_and_infinity (z : ℂ) (a b c : Spinor) (ha : a≠0) (hb : b≠0)
    (hc : c≠0) (hp : Phase z a b c) :
    (a false≠0 ∧ b false≠0 ∧ c false≠0) ∨ (a true≠0 ∧ b true≠0 ∧ c true≠0) := by
  have either (t : Spinor) (hn : t ≠ 0) : t false≠0 ∨ t true≠0 := by
    by_contra! h
    apply hn
    funext p
    cases p
    · exact h.1
    · exact h.2
  have hA := either a ha
  have hB := either b hb
  have hC := either c hc
  obtain ⟨hF,hG⟩ := hp
  by_cases af : a false=0 <;> by_cases bf : b false=0 <;> by_cases cf : c false=0 <;>
    by_cases aT : a true=0 <;> by_cases bT : b true=0 <;> by_cases cT : c true=0 <;>
    simp_all [F,G]

private theorem ray_chart_zero (a : Spinor) (ha : a ≠ 0) (i : Bool) :
    a i = 0 ↔ spinRay a = if i then some 0 else none := by
  cases i
  · simp [spinRay]
  · have h := spinRay_eq_iff a (slope 0) ha (sectionRay_ne_zero (some 0))
    simpa [spinRay,slope,spinorDet] using h.symm

/-- Every simultaneous projective zero lies in the chart where all first
coordinates are nonzero or in the chart where all second coordinates are
nonzero. Their intersection is the product torus. -/
theorem kagome_two_affine_charts {x y : ℕ} [NeZero x] [NeZero y] (z : ℂ) (hz : z^2≠1)
    (g : Edge x y → Spinor) (hg : ∀ e, g e ≠ 0)
    (h : ∀ v : Cell x y × Bool, Phase z (g (honeycombFace v 0)) (g (honeycombFace v 1))
      (g (honeycombFace v 2))) :
    (∀ e, g e false ≠ 0) ∨ (∀ e, g e true ≠ 0) := by
  let v : Cell x y × Bool := ((0,0),true)
  let a := g ∘ honeycombFace v
  have cover (e : Edge x y) : ∃ j : Fin 3, spinRay (g e) = spinRay (a j) := by
    have hm : spinRay (g e) ∈ unorderedThree (spinRay ∘ a) := by
      change _ ∈ unorderedThree (spinRay ∘ g ∘ honeycombFace v)
      rw [← kagome_global_unordered z hz g hg h (e.1,false)]
      rcases e with ⟨u,j⟩
      fin_cases j <;> simp [unorderedThree,honeycombFace]
    simpa [unorderedThree,Fin.exists_fin_succ] using hm
  have lift (p : Bool) (h0 : a 0 p≠0) (h1 : a 1 p≠0) (h2 : a 2 p≠0) (e : Edge x y) :
      g e p ≠ 0 := by
    obtain ⟨j,hj⟩ := cover e
    intro he
    have hzj := (ray_chart_zero (a j) (hg _) p).mpr (hj.symm.trans ((ray_chart_zero (g e) (hg e) p).mp he))
    fin_cases j <;> contradiction
  rcases no_zero_and_infinity z (a 0) (a 1) (a 2) (hg _) (hg _) (hg _) (h v) with
    ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · exact Or.inl (lift false h0 h1 h2)
  · exact Or.inr (lift true h0 h1 h2)

end Baxter.XYZ
