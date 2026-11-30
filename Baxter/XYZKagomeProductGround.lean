/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeColourLift
import Baxter.XYZKagomeQuotient

noncomputable section
open Matrix
namespace Baxter.XYZ

private theorem phase_scalars (z : ℂ) (a b c : Spinor) (l m n : ℂ)
    (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    Phase z (l • a) (m • b) (n • c) ↔ Phase z a b c := by
  have HF : F z (l • a) (m • b) (n • c) = (l*m*n)*F z a b c := by simp [F]; ring
  have HG : G z (l • a) (m • b) (n • c) = (l*m*n)*G z a b c := by simp [G]; ring
  simp [Phase,HF,HG,hl,hm,hn]

private theorem phase_unpermute (z : ℂ) (a : Fin 3 → Spinor) (j : Fin 3 → Fin 3)
    (hj : Function.Injective j) (h : Phase z (a (j 0)) (a (j 1)) (a (j 2))) :
    Phase z (a 0) (a 1) (a 2) := by
  have h01 := hj.ne (by decide : (0:Fin 3) ≠ 1)
  have h02 := hj.ne (by decide : (0:Fin 3) ≠ 2)
  have h12 := hj.ne (by decide : (1:Fin 3) ≠ 2)
  obtain ⟨hf,hg⟩ := h
  generalize hA : j 0 = i at *
  generalize hB : j 1 = k at *
  generalize hC : j 2 = l at *
  fin_cases i <;> fin_cases k <;> fin_cases l <;> first | contradiction |
    exact ⟨by convert hf using 1; unfold F; ring!, by convert hg using 1; unfold G; ring!⟩

private theorem factored_slice {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Face ι)
    (a : ι → Spinor) (s : Word (Outside f)) (j : Triple) :
    productVector a ((split f).symm (j,s)) =
      (∏ k : Outside f, a k.val (s k)) * tensor3 (a (f 0)) (a (f 1)) (a (f 2)) j := by
  classical
  let W := (split f).symm (j,s)
  have he : (W (f 0),W (f 1),W (f 2)) = j :=
    congrArg Prod.fst ((split f).apply_symm_apply (j,s))
  have H (i : Outside f) : W i.val = s i :=
    congrFun (congrArg Prod.snd ((split f).apply_symm_apply (j,s))) i
  change (∏ t, a t (W t)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range f),mul_comm]
  congr 1
  · exact Finset.prod_congr rfl (fun i _ => congrArg (a i.val) (H i))
  · letI : Fintype (Set.range f) := Subtype.fintype _
    calc
      _ = ∏ i : Fin 3, a (f i) (W (f i)) :=
        Fintype.prod_equiv f.toEquivRange.symm _ _ (fun i => by
          have h := congrArg Subtype.val (f.toEquivRange.apply_symm_apply i)
          change f (f.toEquivRange.symm i) = i.val at h
          rw [h])
      _ = _ := by rw [← he]; simp [Fin.prod_univ_three,tensor3,mul_assoc]

/-- Physical rows on a nonzero product force the trilinear phase equations
on each of its faces. -/
theorem kagome_ground_product_local {x y : ℕ} [NeZero x] [NeZero y]
    (z : ℝ) (a : Edge x y → Spinor) (ha : ∀ e, a e ≠ 0)
    (hv : productVector a ∈ kagomeGround x y z) (v : Cell x y × Bool) :
    Phase z (a (honeycombFace v 0)) (a (honeycombFace v 1)) (a (honeycombFace v 2)) := by
  classical
  let f := honeycombFace v
  have hi (i : Outside f) : ∃ b, a i.val b ≠ 0 := by
    by_contra! h
    exact ha i.val (funext h)
  choose s hs using hi
  have hc : (∏ k : Outside f, a k.val (s k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)
  have H := funext ((mem_kagomeGround_iff_rows x y z _).mp hv v s)
  change (rows (z:ℂ)) *ᵥ (fun j => productVector a ((split f).symm (j,s))) = 0 at H
  have HE : (fun j => productVector a ((split f).symm (j,s))) =
      (∏ k : Outside f, a k.val (s k)) • tensor3 (a (f 0)) (a (f 1)) (a (f 2)) :=
    funext (factored_slice f a s)
  rw [HE,Matrix.mulVec_smul,smul_eq_zero] at H
  exact (product_rows _ _ _ _).mp (H.resolve_left hc)

/-- Every product state in the full physical ground space is a scalar
multiple of a proper-colouring phase product (or the zero state). -/
theorem kagome_ground_product_mem_phaseSpan {x y : ℕ} [NeZero x] [NeZero y] (hx : 2 ≤ x)
    (hy : 2 ≤ y) (z : ℝ) (hz : 0 < z) (hz' : z < 1)
    (g : Edge x y → Spinor) (hg : productVector g ∈ kagomeGround x y z) :
    productVector g ∈ kagomePhaseSpan x y z := by
  classical
  by_cases hn : ∀ e, g e ≠ 0
  · letI : Fact (1<x) := ⟨by omega⟩
    letI : Fact (1<y) := ⟨by omega⟩
    have hz2 : (z:ℂ)^2 ≠ 1 := by
      exact_mod_cast (show z^2 ≠ 1 by nlinarith [mul_pos (sub_pos.mpr hz') (by linarith : 0<1+z)])
    have hph := kagome_ground_product_local z g hn hg
    let v : Cell x y × Bool := ((0,0),true)
    obtain ⟨c,b,hc,hb⟩ := kagome_colour_lift (spinRay ∘ g) (spinRay ∘ g ∘ honeycombFace v)
      (kagome_global_unordered z hz2 g hn hph)
    let a := sectionRay ∘ b
    have he (e : Edge x y) : rayScale (g e) • a (c e) = g e := by
      simpa [a,← hb e] using rescale_sectionRay (g e)
    let j := c ∘ honeycombFace v
    have hp : Phase z (a 0) (a 1) (a 2) := by
      apply phase_unpermute z a j (hc v)
      apply (phase_scalars z _ _ _ _ _ _ (rayScale_ne_zero (hn (honeycombFace v 0)))
        (rayScale_ne_zero (hn (honeycombFace v 1))) (rayScale_ne_zero (hn (honeycombFace v 2)))).mp
      change Phase _ (rayScale _ • a (c (honeycombFace v 0)))
        (rayScale _ • a (c (honeycombFace v 1))) (rayScale _ • a (c (honeycombFace v 2)))
      rw [he,he,he]
      exact hph v
    have H : productVector g = (∏ e, rayScale (g e)) • productVector (a ∘ c) := by
      funext W
      simp only [productVector,Pi.smul_apply,smul_eq_mul,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro e _
      exact (congrFun (he e) (W e)).symm
    rw [H]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨c,a,hc,hp,rfl⟩
  · push Not at hn
    obtain ⟨e,he⟩ := hn
    have h : productVector g = 0 := by
      funext W
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he] : g e (W e) = 0)
    rw [h]
    exact Submodule.zero_mem _

end Baxter.XYZ
