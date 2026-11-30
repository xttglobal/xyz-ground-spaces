/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZUnorderedFace
import Baxter.XYZWordCounts
import Baxter.XYZCubeSpan

noncomputable section
open Matrix
namespace Baxter.XYZ
variable {A : Type*} [Fintype A] [DecidableEq A]

def countBox (c : A → Fin 3) (n : ℕ) (hc : ∀ a, (colourSites c a).card = n) (s : Word A) : Box n :=
  let t a : Fin (n+1) := ⟨counts c s a, Nat.lt_succ_of_le ((counts_le c s a).trans_eq (hc a))⟩
  (t 0,t 1,t 2)

theorem countBox_surjective (c : A → Fin 3) (n : ℕ) (hc : ∀ a, (colourSites c a).card = n) :
    Function.Surjective (countBox c n hc) := by
  rintro ⟨i,j,k⟩
  let a : Fin 3 → ℕ := ![i.val,j.val,k.val]
  have H : ∀ d, a d ≤ ((colourSites c d) \ ∅).card := by
    intro d
    simp only [Finset.sdiff_empty, hc]
    fin_cases d <;> dsimp [a] <;> omega
  obtain ⟨s,hs,_⟩ := exists_counts_avoiding c ∅ a H
  refine ⟨s,?_⟩
  ext <;> simp [countBox,hs,a]

def pullCounts (c : A → Fin 3) (n : ℕ) (hc : ∀ a, (colourSites c a).card = n) :
    (Box n → ℂ) →ₗ[ℂ] (Word A → ℂ) := LinearMap.funLeft ℂ ℂ (countBox c n hc)

theorem pullCounts_injective (c : A → Fin 3) (n : ℕ) (hc : ∀ a, (colourSites c a).card = n) :
    Function.Injective (pullCounts c n hc) := by
  intro w w' he
  funext j
  obtain ⟨s,rfl⟩ := countBox_surjective c n hc j
  exact congrFun he s

private theorem remove_face_site (c : A → Fin 3) (f : Face A) (hf : ∀ j, c (f j)=j) (a : Fin 3) :
    colourSites c a \ Finset.univ.map f = (colourSites c a).erase (f a) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase,
    colourSites, Finset.mem_filter]
  constructor
  · rintro ⟨hc,h⟩
    exact ⟨fun he => h ⟨a,he.symm⟩,hc⟩
  · rintro ⟨hi,hc⟩
    refine ⟨hc,?_⟩
    rintro ⟨b,rfl⟩
    rw [hf] at hc
    exact hi (congrArg f hc)

private theorem count_patch (c : A → Fin 3) (f : Face A) (hf : ∀ j, c (f j)=j) (s : Word A)
    (hs : ∀ j, s (f j)=false) (w : Word (Fin 3)) (a : Fin 3) :
    counts c (insertPatch f s w) a = counts c s a + (w a).toNat := by
  have hi : f a ∉ downSites c s a := by simp [hs]
  have H : downSites c (insertPatch f s w) a =
      if w a then insert (f a) (downSites c s a) else downSites c s a := by
    ext i
    by_cases h : i ∈ Set.range f
    · obtain ⟨b,rfl⟩ := h
      by_cases hb : b=a
      · subst b; cases hw : w a <;> simp [hf,hs,hw]
      · cases hw : w a <;> simp [hf,hs,hb,f.injective.eq_iff]
    · have he : i ≠ f a := fun hh => h ⟨a,hh.symm⟩
      cases hw : w a <;> simp [he,insertPatch,h]
  unfold counts
  rw [H]
  cases w a <;> simp [hi]

/-- Exchangeability within each of three equally large colour classes and
the physical equations on one rainbow face put the count array in the full
symmetric triangle kernel. -/
theorem symmetric_reduction (z : ℝ) (c : A → Fin 3) (n : ℕ) (hc : ∀ a, (colourSites c a).card = n)
    (f : Face A) (hf : ∀ j, c (f j)=j) (v : Word A → ℂ)
    (hv : ∀ a b, c a=c b → ∀ s, v s = v (s ∘ Equiv.swap a b))
    (hrow : liftFace f (h z - e z • 1) *ᵥ v = 0) :
    v ∈ (cubeSpace z n).map (pullCounts c n hc) := by
  let σ := (countBox_surjective c n hc).hasRightInverse.choose
  have hσ : Function.RightInverse σ (countBox c n hc) :=
    (countBox_surjective c n hc).hasRightInverse.choose_spec
  let w : Box n → ℂ := v ∘ σ
  have factor (s : Word A) : v s = w (countBox c n hc s) := by
    apply eq_of_same_counts c v hv
    funext a
    have H := hσ (countBox c n hc s)
    fin_cases a
    · exact (congrArg (fun j : Box n => j.1.val) H).symm
    · exact (congrArg (fun j : Box n => j.2.1.val) H).symm
    · exact (congrArg (fun j : Box n => j.2.2.val) H).symm
  refine ⟨w,?_,funext (fun s => (factor s).symm)⟩
  intro i hi j hj k hk
  let r : Fin 3 → ℕ := ![i,j,k]
  have Hr (a) : r a ≤ ((colourSites c a) \ Finset.univ.map f).card := by
    rw [remove_face_site c f hf,Finset.card_erase_of_mem (by simp [colourSites,hf]),hc]
    fin_cases a <;> dsimp [r] <;> omega
  obtain ⟨s,hs,hf0⟩ := exists_counts_avoiding c _ r Hr
  have hzero (a) : s (f a) = false := hf0 _ (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have slice (b : Fin 3 → Bool) : v (insertPatch f s b) =
      readBox w (i+(b 0).toNat) (j+(b 1).toNat) (k+(b 2).toNat) := by
    rw [factor]
    apply congrArg w
    have H (a) := (count_patch c f hf s hzero b a).trans (by rw [hs])
    have hb (a) : (b a).toNat ≤ 1 := by cases b a <;> decide
    ext <;> simp [countBox,indexBox,H,r,Nat.mod_eq_of_lt (show i+(b 0).toNat < n+1 by
      have := hb 0; omega),Nat.mod_eq_of_lt (show j+(b 1).toNat < n+1 by have := hb 1; omega),
      Nat.mod_eq_of_lt (show k+(b 2).toNat < n+1 by have := hb 2; omega)]
  have HP := (unordered_face_rule z f v).mp hrow
  exact ⟨by simpa [Fin.sum_univ_three,slice,add_assoc] using HP s false,
         by simpa [Fin.sum_univ_three,slice,add_assoc] using HP s true⟩

omit [DecidableEq A] in
theorem affine_pull_product (c : A → Fin 3) (n : ℕ) (hc : ∀ a, (colourSites c a).card = n)
    (x y t : ℂ) : pullCounts c n hc (affineMoments n x y t) =
      productVector ((fun j => slope (![x,y,t] j)) ∘ c) := by
  funext s
  let X : Fin 3 → ℂ := ![x,y,t]
  have part (a : Fin 3) : (∏ i, if c i=a ∧ s i=true then X a else 1) =
      (X a)^(counts c s a) := by
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    apply congrArg Finset.card
    ext i
    simp
  have split' (i : A) : slope (X (c i)) (s i) =
      (if c i=0 ∧ s i=true then X 0 else 1) * (if c i=1 ∧ s i=true then X 1 else 1) *
        (if c i=2 ∧ s i=true then X 2 else 1) := by
    generalize c i = a, s i = b
    fin_cases a <;> cases b <;> simp (config := {decide := true}) [slope]
  change x^(counts c s 0)*y^(counts c s 1)*t^(counts c s 2) = ∏ i, slope (X (c i)) (s i)
  simp_rw [split', Finset.prod_mul_distrib, part]
  rfl

end Baxter.XYZ
