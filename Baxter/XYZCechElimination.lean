/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic

/-! Finite column elimination in the ordinary-cohomology filtration.
The total cochain is a family indexed by the exterior degree p. Its
component belongs to Čech degree p+s at total degree s. -/
noncomputable section
namespace Baxter.XYZ.Cech

structure Columns where
  C : ℕ → ModuleCat ℂ
  G (p : ℕ) (q : ℤ) : Submodule ℂ (C p)
  V (p : ℕ) : C p →ₗ[ℂ] C p
  H (p : ℕ) : C (p+1) →ₗ[ℂ] C p
  vv (p) (v) : V p (V p v) = 0
  hh (p) (v) : H p (H (p+1) v) = 0
  vh (p) (v) : V p (H p v) = -H p (V (p+1) v)
  gv (p q) (v) : v ∈ G p q → V p v ∈ G p (q+1)
  gh (p q) (v) : v ∈ G (p+1) q → H p v ∈ G p q

namespace Columns

variable (T : Columns)

abbrev Cochain := (p : ℕ) → T.C p

def D : T.Cochain →ₗ[ℂ] T.Cochain :=
  LinearMap.pi fun p => (T.V p).comp (LinearMap.proj p) + (T.H p).comp (LinearMap.proj (p+1))

@[simp] theorem D_apply (v : T.Cochain) (p : ℕ) :
    T.D v p = T.V p (v p) + T.H p (v (p+1)) := rfl

theorem D_square (v : T.Cochain) : T.D (T.D v) = 0 := by
  funext p
  simp [T.vv,T.hh,T.vh]

def grade (s : ℤ) (v : T.Cochain) := ∀ p, v p ∈ T.G p (p+s)

def bounded (n : ℕ) (v : T.Cochain) := ∀ i, n < i → v i = 0

theorem D_grade {s : ℤ} {v : T.Cochain} (h : T.grade s v) : T.grade (s+1) (T.D v) := by
  intro p
  change T.V p (v p) + T.H p (v (p+1)) ∈ T.G p ((p:ℤ)+(s+1))
  apply Submodule.add_mem
  · simpa only [add_assoc] using T.gv p _ _ (h p)
  · have he : ((p+1:ℕ):ℤ)+s = (p:ℤ)+(s+1) := by push_cast; ring
    simpa only [he] using T.gh p _ _ (h (p+1))

/-- A representative of a vertical class at p in the image of the
horizontal map on vertical cohomology. The primitives are homogeneous. -/
def lifted (p : ℕ) (q : ℤ) (v : T.C p) :=
  ∃ b ∈ T.G p (q-1), ∃ c ∈ T.G (p+1) q,
    T.V (p+1) c = 0 ∧ v = T.V p b + T.H p c

theorem lifted_zero (p : ℕ) (q : ℤ) : T.lifted p q 0 :=
  ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,map_zero _,by simp⟩

theorem lifted_add {p : ℕ} {q : ℤ} {v w : T.C p} (hv : T.lifted p q v) (hw : T.lifted p q w) :
    T.lifted p q (v+w) := by
  obtain ⟨a,ha,b,hb,hz,rfl⟩ := hv
  obtain ⟨c,hc,d,hd,hz',rfl⟩ := hw
  exact ⟨a+c,Submodule.add_mem _ ha hc,b+d,Submodule.add_mem _ hb hd,by simp [hz,hz'],by simp; abel⟩

private theorem single_grade {i : ℕ} {s : ℤ} (w : T.C i) (hw : w ∈ T.G i (i+s)) :
    T.grade s (Pi.single i w) := by
  intro p
  by_cases hp : p = i
  · subst p
    simpa using hw
  · simp [Pi.single_eq_of_ne hp]

/-- Remove one leading column. The boundary used in the removal has
two adjacent components, the second a vertical cocycle. -/
private theorem remove_top (n : ℕ) (s : ℤ) (v : T.Cochain)
    (hgr : T.grade s v) (hb : T.bounded (n+1) v)
    (hl : T.lifted (n+1) ((n+1:ℕ)+s) (v (n+1))) :
    ∃ a : T.Cochain, T.grade (s-1) a ∧ T.bounded (n+2) a ∧
      T.grade s (v-T.D a) ∧ T.bounded n (v-T.D a) := by
  obtain ⟨b,hbgr,c,hcgr,hc,he⟩ := hl
  let a : T.Cochain := Pi.single (n+1) b + Pi.single (n+2) c
  have ha : T.grade (s-1) a := by
    have h₁ := T.single_grade (s := s-1) b (by convert hbgr using 2; ring)
    have h₂ := T.single_grade (s := s-1) c (by convert hcgr using 2; push_cast; ring)
    exact fun i => Submodule.add_mem _ (h₁ i) (h₂ i)
  have az (i : ℕ) (hi : i ≠ n+1) (hi' : i ≠ n+2) : a i = 0 := by
    simp [a,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi']
  refine ⟨a,ha,fun i hi => az i (by omega) (by omega),?_,?_⟩
  · have hdr : T.grade s (T.D a) := by simpa using T.D_grade ha
    exact fun i => Submodule.sub_mem _ (hgr i) (hdr i)
  · intro i hi
    by_cases h₁ : i = n+1
    · subst i
      simpa [a,Pi.single_eq_of_ne,show n+1 ≠ n+2 by omega,show n+2 ≠ n+1 by omega] using
        sub_eq_zero.mpr he
    · by_cases h₂ : i = n+2
      · subst i
        simp [a,hb (n+2) (by omega),Pi.single_eq_of_ne,hc]
      · simp [hb i (by omega),az i h₁ h₂,az (i+1) (by omega) (by omega)]

/-- If all positive diagonal classes are boundaries on the first page,
every degree-zero total cocycle is cohomologous to a vertical cocycle
concentrated in the physical column. -/
theorem edge_surjective (lift : ∀ p, 0 < p → ∀ v ∈ T.G p p,
    T.V p v = 0 → T.lifted p p v) (N : ℕ) (v : T.Cochain)
    (hg : T.grade 0 v) (hb : T.bounded N v) (hz : T.D v = 0) :
    ∃ a : T.Cochain, T.grade (-1) a ∧ T.bounded (N+1) a ∧
      T.bounded 0 (v - T.D a) ∧ T.D (v-T.D a) = 0 := by
  induction N generalizing v with
  | zero => exact ⟨0,fun _ => Submodule.zero_mem _,fun _ _ => rfl,by simpa using hb,by simpa using hz⟩
  | succ n ih =>
    have hc : T.V (n+1) (v (n+1)) = 0 := by
      simpa [hb (n+2) (by omega)] using congrFun hz (n+1)
    have hl := lift (n+1) (by omega) (v (n+1)) (by simpa using hg (n+1)) hc
    obtain ⟨a,ha,hb',hg',hlo⟩ := T.remove_top n 0 v hg hb (by simpa using hl)
    obtain ⟨b,hbgr,hb'',hfinal,hz'⟩ := ih (v-T.D a) hg' hlo (by simp [hz,T.D_square])
    have he : v - T.D (a+b) = v - T.D a - T.D b := by rw [map_add,sub_add_eq_sub_sub]
    exact ⟨a+b,fun i => Submodule.add_mem _ (ha i) (hbgr i),
      fun i hi => by simp [hb' i hi,hb'' i (by omega)],by simpa only [he] using hfinal,
      by simpa only [he] using hz'⟩

/-- A higher-column primitive for a physical boundary descends to column one
when the other incoming cohomology groups vanish on page two. The surviving
map on the physical column is the horizontal map on vertical zero-cocycles. -/
theorem edge_injective (empty : T.G 0 (-1) = ⊥)
    (lift : ∀ n : ℕ, ∀ v ∈ T.G (n+2) (n+1), T.V (n+2) v = 0 →
      (∃ t ∈ T.G (n+1) n, T.H (n+1) v = T.V (n+1) t) →
      T.lifted (n+2) (n+1) v)
    (N : ℕ) (v : T.Cochain) (hg : T.grade (-1) v) (hb : T.bounded (N+1) v)
    (hz : T.bounded 0 (T.D v)) :
    ∃ c ∈ T.G 1 0, T.V 1 c = 0 ∧ T.D v 0 = T.H 0 c := by
  induction N generalizing v with
  | zero =>
    have h₀ : v 0 = 0 := by simpa [empty] using hg 0
    exact ⟨v 1,by simpa using hg 1,by simpa [hb 2 (by omega)] using hz 1 (by omega),
      by simp [h₀]⟩
  | succ n ih =>
    have hc : T.V (n+2) (v (n+2)) = 0 := by
      simpa [hb (n+3) (by omega)] using hz (n+2) (by omega)
    have hsum : T.V (n+1) (v (n+1)) + T.H (n+1) (v (n+2)) = 0 := hz (n+1) (by omega)
    have hneg : T.H (n+1) (v (n+2)) = T.V (n+1) (-v (n+1)) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right hsum
    have h₁ : v (n+1) ∈ T.G (n+1) n := by simpa using hg (n+1)
    have h₂ : v (n+2) ∈ T.G (n+2) (n+1) := by convert hg (n+2) using 2; push_cast; ring
    have hl := lift n _ h₂ hc ⟨_,(T.G (n+1) n).neg_mem h₁,hneg⟩
    have hq : ((n+2:ℕ):ℤ)+(-1) = (n:ℤ)+1 := by push_cast; ring
    obtain ⟨a,_,_,hg',hb'⟩ := T.remove_top (n+1) (-1) v hg hb (by
      change T.lifted (n+2) (((n+2:ℕ):ℤ)+(-1)) (v (n+2))
      rw [hq]
      exact hl)
    have he : T.D (v-T.D a) = T.D v := by simp [T.D_square]
    obtain ⟨c,hgr,hvc,hw⟩ := ih (v-T.D a) hg' hb' (by simpa only [he] using hz)
    exact ⟨c,hgr,hvc,by simpa only [he] using hw⟩

end Columns
end Baxter.XYZ.Cech
