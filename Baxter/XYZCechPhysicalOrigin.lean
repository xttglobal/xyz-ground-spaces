/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechKoszul
import Baxter.XYZCechConstants
import Baxter.XYZKagomeQuotient

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Cech

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Exponent on the standard Laurent intersection of a computational word
in the homogeneous spin coordinates of degree one. -/
def wordPower (w : Word J) (i : J) : ℤ := if w i then 1 else 0

/-- The monomial of a spectator word in the twist of the source of a
single black or white trilinear equation. -/
def spectatorPower (f : Face J) (s : Word (Outside f)) : Monomial J :=
  wordPower ((split f).symm ((false,false,false),s))

omit [Fintype J] in
theorem spectator_add_face (f : Face J) (s : Word (Outside f)) (j : Triple) :
    spectatorPower f s + faceExponent f j = wordPower ((split f).symm (j,s)) := by
  let b := (split f).symm ((false,false,false),s)
  let v := (split f).symm (j,s)
  have hb : ((b (f 0),b (f 1),b (f 2)),fun i : Outside f => b i.val) = ((false,false,false),s) :=
    (split f).apply_symm_apply _
  have hv : ((v (f 0),v (f 1),v (f 2)),fun i : Outside f => v i.val) = (j,s) :=
    (split f).apply_symm_apply _
  obtain ⟨hb₀,hbS⟩ := Prod.mk.inj hb
  obtain ⟨hv₀,hvS⟩ := Prod.mk.inj hv
  simp only [Prod.mk.injEq] at hb₀
  rcases j with ⟨j₀,j₁,j₂⟩
  simp only [Prod.mk.injEq] at hv₀
  funext i
  change wordPower b i + faceExponent f _ i = wordPower v i
  by_cases h₀ : i = f 0
  · subst i
    simp [wordPower,faceExponent,insertFace,hb₀.1,hv₀.1]
  by_cases h₁ : i = f 1
  · subst i
    simp [wordPower,faceExponent,insertFace,h₀,hb₀.2.1,hv₀.2.1]
  by_cases h₂ : i = f 2
  · subst i
    simp [wordPower,faceExponent,insertFace,h₀,h₁,hb₀.2.2,hv₀.2.2]
  have h : i ∉ Set.range f := by rintro ⟨t,rfl⟩; fin_cases t <;> contradiction
  have e : b i = v i := congrFun (hbS.trans hvS.symm) ⟨i,h⟩
  simp [wordPower,faceExponent,insertFace,h₀,h₁,h₂,e]

omit [Fintype J] in
theorem equation_spectator (z : ℂ) (f : Face J) (p : Bool) (s : Word (Outside f)) :
    equation z f p (Finsupp.single (spectatorPower f s) 1) =
      ∑ j : Triple, rows z p j • Finsupp.single (wordPower ((split f).symm (j,s))) 1 := by
  simp only [equation,LinearMap.sum_apply,LinearMap.smul_apply,LinearEquiv.coe_coe,translate,
    Finsupp.domLCongr_single,Equiv.coe_addRight,spectator_add_face]

def spectatorTwist (f : Face J) (i : J) : ℤ := if i ∈ Set.range f then 0 else 1

omit [Fintype J] in
private theorem spectator_bits (f : Face J) (s : Word (Outside f)) :
    (∀ i, ((split f).symm ((false,false,false),s)) (f i) = false) ∧
    (∀ i : Outside f, ((split f).symm ((false,false,false),s)) i.val = s i) := by
  let b := (split f).symm ((false,false,false),s)
  have hb : ((b (f 0),b (f 1),b (f 2)),fun i : Outside f => b i.val) = ((false,false,false),s) :=
    (split f).apply_symm_apply _
  obtain ⟨hb₀,hbS⟩ := Prod.mk.inj hb
  simp only [Prod.mk.injEq] at hb₀
  exact ⟨fun i => by fin_cases i; exacts [hb₀.1,hb₀.2.1,hb₀.2.2],congrFun hbS⟩

omit [Fintype J] in
/-- The complete degree-zero chart box in a one-equation column consists
of the spectator monomials, with all three incident exponents forced to zero. -/
theorem spectator_box (f : Face J) : closedBox (spectatorTwist f) = Set.range (spectatorPower f) := by
  classical
  ext k
  constructor
  · intro hk
    let s : Word (Outside f) := fun i => decide (k i.val = 1)
    refine ⟨s,?_⟩
    funext i
    have h := hk i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hi
      simp [spectatorPower,wordPower,(spectator_bits f s).1]
      simpa [spectatorTwist] using (show 0 = k (f a) by
        simp [spectatorTwist] at h
        omega)
    · let t : Outside f := ⟨i,hi⟩
      have he := (spectator_bits f s).2 t
      change (if ((split f).symm ((false,false,false),s)) t.val then 1 else 0) = k i
      rw [he]
      simp [t,s,spectatorTwist,hi] at h ⊢
      split <;> omega
  · rintro ⟨s,rfl⟩ i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hi
      simp [spectatorTwist,spectatorPower,wordPower,(spectator_bits f s).1]
    · simp [spectatorTwist,hi,spectatorPower,wordPower]
      split <;> omega

/-- On the weight-one exponent box the Laurent monomial is the matching
computational-basis covector. -/
def physicalSymbol : Laurent J →ₗ[ℂ] Module.Dual ℂ (Word J → ℂ) :=
  Finsupp.lsum ℂ (fun k => LinearMap.toSpanSingleton ℂ _ (LinearMap.proj (fun i => decide (k i = 1))))

omit [Fintype J] [DecidableEq J] in
theorem physicalSymbol_word (w : Word J) :
    physicalSymbol (Finsupp.single (wordPower w) 1) = LinearMap.proj w := by
  have hw : (fun i => decide (wordPower w i = 1)) = w := by
    funext i
    cases h : w i <;> simp [wordPower,h]
  simp [physicalSymbol,hw]

omit [Fintype J] in
/-- Multiplication at the physical origin gives precisely the face
functional, with all spectator polarisations included. -/
theorem origin_face_functional (z : ℂ) (f : Face J) (p : Bool) (s : Word (Outside f)) :
    physicalSymbol (equation z f p (Finsupp.single (spectatorPower f s) 1)) =
      faceFunctional z f s p := by
  rw [equation_spectator,map_sum]
  simp only [map_smul,physicalSymbol_word]
  apply LinearMap.ext
  intro v
  rw [LinearMap.sum_apply]
  rfl

omit [Fintype J] in
/-- The image of the entire global one-equation column in physical
covectors is the span of the row with every spectator polarisation. -/
theorem origin_column_image (z : ℂ) (f : Face J) (p : Bool) :
    (Supported (closedBox (spectatorTwist f))).map (physicalSymbol.comp (equation z f p)) =
      Submodule.span ℂ (Set.range (fun s => faceFunctional z f s p)) := by
  classical
  rw [spectator_box]
  change (Finsupp.supported ℂ ℂ _).map _ = _
  rw [Finsupp.supported_eq_span_single,Submodule.map_span]
  congr 1
  ext l
  constructor
  · rintro ⟨_,⟨_,⟨s,rfl⟩,rfl⟩,rfl⟩
    exact ⟨s,(origin_face_functional z f p s).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨_,⟨_,⟨s,rfl⟩,rfl⟩,origin_face_functional z f p s⟩

variable (x y : ℕ) [NeZero x] [NeZero y]

def originRelations (z : ℝ) (t : Bool) : Submodule ℂ (Covector x y) :=
  Submodule.span ℂ {l | ∃ (u : Cell x y) (s : Word (Outside (honeycombFace (u,t)))) (p : Bool),
    l = physicalSymbol (equation z (honeycombFace (u,t)) p (Finsupp.single (spectatorPower _ s) 1))}

omit [NeZero x] [NeZero y] in
theorem originRelations_eq (z : ℝ) (t : Bool) : originRelations x y z t = physicalRows x y z t := by
  simp only [originRelations,physicalRows,origin_face_functional]

theorem origin_relation_annihilator (z : ℝ) :
    originRelations x y z false ⊔ originRelations x y z true = (kagomeGround x y z).dualAnnihilator := by
  rw [originRelations_eq,originRelations_eq,kagomeGround_annihilator]

end Baxter.XYZ.Cech
