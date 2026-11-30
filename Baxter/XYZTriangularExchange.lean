/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZUnorderedFace
import Baxter.XYZSpaces
import Mathlib.GroupTheory.Perm.ClosureSwap

noncomputable section
open Matrix
namespace Baxter.XYZ

/-- Permutations fixing an amplitude function pointwise under reindexing. -/
def symmetries {A : Type*} (v : Word A → ℂ) : Submonoid (Equiv.Perm A) where
  carrier := {π | ∀ s, v s = v (s ∘ π)}
  one_mem' := fun _ => rfl
  mul_mem' {a _} ha hb := fun s => (ha s).trans (hb (s ∘ a))

private def offset (q : Bool) : Fin 6 → ℤ × ℤ :=
  if q then ![(2,0),(1,0),(0,0),(1,1),(0,1),(0,2)]
  else ![(0,0),(1,0),(2,0),(0,1),(1,1),(0,2)]

private def baseOffset : Fin 4 → ℤ × ℤ := ![(0,0),(1,0),(0,1),(1,1)]
private def offsetFace (t : Fin 4) : Fin 3 → ℤ × ℤ :=
  let b := baseOffset t
  let d : ℤ := if t=3 then -1 else 1
  ![b,(b.1+d,b.2),(b.1,b.2+d)]

private theorem shape : ∀ q t, ∃ r : Fin 4, ∃ π : Equiv.Perm (Fin 3),
    ∀ i, offset q (seedSites t i) = offsetFace r (π i) := by decide

private def place {x y : ℕ} (u : Cell x y) (a : ℤ × ℤ) : Cell x y :=
  (u.1 + a.1,u.2 + a.2)

private theorem seed_injective {x y : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (u : Cell x y) (q : Bool) :
    Function.Injective (fun i => place u (offset q i)) := by
  have H : ∀ b, Function.Injective (fun i =>
      (((offset b i).1 : ZMod 3), ((offset b i).2 : ZMod 3))) := by decide
  intro i j he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [place, add_right_inj] at h₁ h₂
  apply H q
  apply Prod.ext
  · simpa only [map_intCast] using congrArg (ZMod.castHom hx (ZMod 3)) h₁
  · simpa only [map_intCast] using congrArg (ZMod.castHom hy (ZMod 3)) h₂

private def torusSeed {x y k : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (u : Cell x y) (q : Bool)
    (a : Fin 6 → Fin k) : Fin 6 ↪ (Cell x y × Fin k) :=
  ⟨fun i => (place u (offset q i),a i), fun _ _ h => seed_injective hx hy u q (congrArg Prod.fst h)⟩

private theorem place_face {x y : ℕ} (u : Cell x y) (t : Fin 4) (i : Fin 3) :
    triSites (place u (baseOffset t), decide (t=3)) i = place u (offsetFace t i) := by
  fin_cases t <;> fin_cases i <;> simp [triSites, place, baseOffset, offsetFace, Matrix.cons_val] <;> ring

private theorem face_in_torus {x y k : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y)
    (u : Cell x y) (q : Bool) (a : Fin 6 → Fin k) (t : Fin 4) :
    ∃ v : (Cell x y × Bool) × (Fin 3 → Fin k), ∃ π : Equiv.Perm (Fin 3),
      ∀ j, ((seedFace t).trans (torusSeed hx hy u q a)) j = triangularConstituents hx hy v (π j) := by
  obtain ⟨r,π,he⟩ := shape q t
  refine ⟨((place u (baseOffset r), decide (r=3)),fun i => a (seedSites t (π.symm i))),π,?_⟩
  intro j
  apply Prod.ext
  · change place u (offset q (seedSites t j)) = triSites _ _
    rw [he,place_face]
    rfl
  · simp [seedFace, torusSeed, triangularConstituents, constituentFace]

theorem triangular_local_kernels {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (hk : 0 < k) (z : ℝ) {v : Word (Cell x y × Fin k) → ℂ}
    (hv : v ∈ triangularGround hx hy k z) :
    ∀ t, liftFace (triangularConstituents hx hy t) (h z - e z • 1) *ᵥ v = 0 := by
  have he := (mem_energySpace _ _ _).mp hv.2
  rw [triangularH, smul_mulVec, triangular_energy_eq hk, ← smul_smul] at he
  have hscale : (1/(2*(k:ℂ))) ≠ 0 := by exact one_div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hk.ne'))
  exact (volume_energy_iff _ _ v).mp ((smul_right_injective _ hscale) he)

private theorem translated_swap {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (hk : 0 < k) (z : ℝ) (hz : 0 < z) (hz' : z < 1) {v : Word (Cell x y × Fin k) → ℂ}
    (hv : v ∈ triangularGround hx hy k z) (u : Cell x y) (q : Bool) (a b : Fin k) :
    Equiv.swap (place u (offset q 0),a) (place u (offset q 4),b) ∈ symmetries v := by
  let α : Fin 6 → Fin k := fun i => if i=0 then a else b
  let g := torusSeed hx hy u q α
  have H (t : Fin 4) : liftFace ((seedFace t).trans g) (h z - e z • 1) *ᵥ v = 0 := by
    obtain ⟨j,π,he⟩ := face_in_torus hx hy u q α t
    exact relabel_face π he z v (triangular_local_kernels hx hy hk z hv j)
  have h0 : g 0 = (place u (offset q 0),a) := by simp [g,torusSeed,α]
  have h4 : g 4 = (place u (offset q 4),b) := by simp [g,torusSeed,α]
  intro s
  simpa only [h0,h4] using embedded_exchange z hz hz' g v H s

theorem onsite_swap {A : Type*} [DecidableEq A] {k : ℕ} {v : Word (A × Fin k) → ℂ}
    (h : OnsiteSymmetric v) (u : A) (a b : Fin k) :
    Equiv.swap (u,a) (u,b) ∈ symmetries v := by
  intro s
  let π : A → Equiv.Perm (Fin k) := fun t => if t=u then Equiv.swap a b else 1
  rw [← h π s]
  congr 1
  funext ⟨t,j⟩
  change s (t,π t j) = s (Equiv.swap (u,a) (u,b) (t,j))
  by_cases ht : t=u
  · subst t
    by_cases ha : j=a
    · subst j; simp [π]
    by_cases hb : j=b
    · subst j; simp [π]
    simp [π, Equiv.swap_apply_of_ne_of_ne, ha,hb]
  · simp [π, ht, Equiv.swap_apply_of_ne_of_ne]

/-- Every physical ground vector is fixed by any exchange of individual
spin-half constituents between sites of the same colour. -/
theorem triangular_same_colour_swap {x y k : ℕ} [NeZero x] [NeZero y] (hx : 3 ∣ x) (hy : 3 ∣ y)
    (hk : 0 < k) (z : ℝ) (hz : 0 < z) (hz' : z < 1) {v : Word (Cell x y × Fin k) → ℂ}
    (hv : v ∈ triangularGround hx hy k z) (u w : Cell x y)
    (hc : triColour hx hy u = triColour hx hy w) (a b : Fin k) :
    Equiv.swap (u,a) (w,b) ∈ symmetries v := by
  let P (d : Cell x y) := ∀ t (i j : Fin k), Equiv.swap (t,i) (t+d,j) ∈ symmetries v
  let shifts : AddSubgroup (Cell x y) := {
    carrier := P
    zero_mem' := by intro t i j; simpa using onsite_swap hv.1 t i j
    add_mem' := by
      intro d e hd he t i j
      have h1 := hd t i (⟨0,hk⟩ : Fin k)
      have h2 := he (t+d) (⟨0,hk⟩ : Fin k) j
      simpa only [add_assoc] using SubmonoidClass.swap_mem_trans (symmetries v) h1 h2
    neg_mem' := by
      intro d hd t i j
      have h1 := hd (t + -d) j i
      simpa [Equiv.swap_comm (t + -d,j)] using h1 }
  have hd : ((1,1) : Cell x y) ∈ shifts := by
    intro t i j
    change Equiv.swap (t,i) ((t.1+1,t.2+1),j) ∈ symmetries v
    simpa [place,offset,Matrix.cons_val] using translated_swap hx hy hk z hz hz' hv t false i j
  have he : ((-2,1) : Cell x y) ∈ shifts := by
    intro t i j
    have h1 := translated_swap hx hy hk z hz hz' hv (t.1-2,t.2) true i j
    change Equiv.swap (t,i) ((t.1 + -2,t.2+1),j) ∈ symmetries v
    simpa [place,offset,Matrix.cons_val, sub_eq_add_neg] using h1
  obtain ⟨p,hp⟩ := ZMod.intCast_surjective (w.1-u.1)
  obtain ⟨q,hq⟩ := ZMod.intCast_surjective (w.2-u.2)
  have hdiv : (3:ℤ) ∣ q-p := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hp' := congrArg (ZMod.castHom hx (ZMod 3)) hp
    have hq' := congrArg (ZMod.castHom hy (ZMod 3)) hq
    simp only [map_intCast,map_sub] at hp' hq'
    unfold triColour at hc
    push_cast
    linear_combination hq'-hp'+hc
  obtain ⟨l,hl⟩ := hdiv
  have hd' := shifts.add_mem (shifts.zsmul_mem hd (q-l)) (shifts.zsmul_mem he l)
  have hshift : (q-l) • ((1,1) : Cell x y) + l • ((-2,1) : Cell x y) = w-u := by
    ext
    · change (q-l) • (1:ZMod x) + l • (-2:ZMod x) = w.1-u.1
      rw [← hp]
      simp only [zsmul_eq_mul, Int.cast_sub, mul_one]
      have hh : q-l+l*(-2) = p := by omega
      simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using
        congrArg (fun j : ℤ => (j : ZMod x)) hh
    · change (q-l) • (1:ZMod y) + l • (1:ZMod y) = w.2-u.2
      rw [← hq]
      simp [zsmul_eq_mul]
  rw [hshift] at hd'
  simpa using (show P (w-u) from hd') u a b

/-- Geometry of the two translated patches. This statement also applies on
the integer plane, where both modulus parameters are zero. -/
theorem geometric_seed {x y : ℕ} (hx : 3∣x) (hy : 3∣y) (u : Cell x y) (b : Bool) :
    ∃ g : Fin 6 ↪ Cell x y, g 0=u ∧ g 4 = u + (if b then (-2,1) else (1,1)) ∧
      ∀ t : Fin 4, ∃ q : Cell x y × Bool, ∃ π : Equiv.Perm (Fin 3),
        ∀ j, g (seedFace t j) = triSites q (π j) := by
  let o : Cell x y := if b then (u.1-2,u.2) else u
  let g : Fin 6 ↪ Cell x y := ⟨fun i => place o (offset b i),seed_injective hx hy o b⟩
  refine ⟨g,?_,?_,?_⟩
  · cases b <;> simp [g,o,place,offset]
  · cases b <;> ext <;> simp [g,o,place,offset,Matrix.cons_val,sub_eq_add_neg]
  · intro t
    obtain ⟨v,π,he⟩ := face_in_torus hx hy o b (fun _ => (0:Fin 1)) t
    exact ⟨v.1,π,fun j => congrArg Prod.fst (he j)⟩

end Baxter.XYZ
