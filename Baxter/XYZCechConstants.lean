/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechLaurent

/-! Restrictions of degree-zero cocycles on the product of the
two standard affine charts of each spin projective line. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {J : Type}

/-- Exponents allowed on one full-dimensional affine chart. -/
def orthant (d : Monomial J) (σ : J → Bool) : Set (Monomial J) :=
  {k | ∀ i, k ∈ chart d (i,σ i)}

abbrev affineFamilies (d : Monomial J) := (σ : J → Bool) → Supported (orthant d σ)

/-- A family glues exactly when the restrictions of all its chart polynomials
to the common Laurent intersection agree. Every individual chart inclusion
is injective. -/
def zeroCocycles (d : Monomial J) : Submodule ℂ (affineFamilies d) where
  carrier := {a | ∀ σ τ, (a σ).val = (a τ).val}
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb σ τ := by change _ + _ = _ + _; rw [ha σ τ,hb σ τ]
  smul_mem' c _ ha σ τ := by change c • _ = c • _; rw [ha σ τ]

def closedBox (d : Monomial J) : Set (Monomial J) := {k | ∀ i, 0 ≤ k i ∧ k i ≤ d i}

theorem global_support (d : Monomial J) (a : zeroCocycles d) (σ : J → Bool) :
    (a.val σ).val ∈ Supported (closedBox d) := by
  intro k hk i
  have inChart (τ : J → Bool) : k ∈ orthant d τ := by
    have hp := (a.val τ).property
    rw [Finsupp.mem_supported] at hp
    have he := a.property σ τ
    rw [← he] at hp
    exact hp hk
  exact ⟨inChart (fun _ => false) i,inChart (fun _ => true) i⟩

/-- The zero-cocycles are exactly the Laurent polynomials whose exponents
are simultaneously inside all of the global spin-degree windows. -/
def globalCoordinates (d : Monomial J) : zeroCocycles d ≃ₗ[ℂ] Supported (closedBox d) where
  toFun a := ⟨(a.val (fun _ => false)).val,global_support d a _⟩
  invFun f := ⟨fun σ => ⟨f.val,by
    refine Finsupp.supported_mono ?_ f.property
    intro k hk i
    change if σ i then k i ≤ d i else 0 ≤ k i
    cases σ i
    · exact (hk i).1
    · exact (hk i).2⟩,fun _ _ => rfl⟩
  left_inv a := by
    apply Subtype.ext
    funext σ
    apply Subtype.ext
    exact a.property _ _
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A constant is represented on every affine chart by the same Laurent
monomial of exponent zero. -/
def constantSection (c : ℂ) : zeroCocycles (0 : Monomial J) := by
  refine ⟨fun σ => ⟨Finsupp.single 0 c,Finsupp.single_mem_supported ℂ _ ?_⟩,
    fun _ _ => rfl⟩
  intro i
  cases σ i <;> simp [chart]

theorem constantSection_chart (c : ℂ) (σ : J → Bool) :
    ((constantSection (J := J) c).val σ).val = Finsupp.single 0 c := rfl

/-- Every weight-zero cocycle has one constant representative, with the
same restriction on every affine chart. -/
theorem constant_representative (a : zeroCocycles (0 : Monomial J)) :
    ∃! c : ℂ, ∀ σ, (a.val σ).val = Finsupp.single 0 c := by
  classical
  let σ₀ : J → Bool := fun _ => false
  let c := (a.val σ₀).val 0
  have hc (σ : J → Bool) : (a.val σ).val = Finsupp.single 0 c := by
    rw [a.property σ σ₀]
    ext k
    by_cases h : k = 0
    · simp [h,c]
    · have hout : k ∉ closedBox (0 : Monomial J) := by
        intro hk
        apply h
        funext i
        exact le_antisymm (hk i).2 (hk i).1
      have hz := (Finsupp.mem_supported' ℂ _).mp (global_support _ a σ₀) k hout
      simp [Ne.symm h,hz]
  refine ⟨c,hc,fun b hb => ?_⟩
  have h := congrArg (fun f : Laurent J => f 0) ((hb σ₀).symm.trans (hc σ₀))
  simpa using h

def ambientConstants : ℂ ≃ₗ[ℂ] zeroCocycles (0 : Monomial J) where
  toFun := constantSection
  invFun a := (a.val (fun _ => false)).val 0
  left_inv c := by change Finsupp.single 0 c 0 = c; simp
  right_inv a := by
    obtain ⟨c,hc,_⟩ := constant_representative a
    have h := congrArg (fun f : Laurent J => f 0) (hc (fun _ => false))
    simp at h
    apply Subtype.ext
    funext σ
    apply Subtype.ext
    change Finsupp.single 0 ((a.val (fun _ => false)).val 0) = _
    rw [h,hc]
  map_add' a b := by
    apply Subtype.ext
    funext σ
    apply Subtype.ext
    change Finsupp.single 0 (a+b) = Finsupp.single 0 a + Finsupp.single 0 b
    exact Finsupp.single_add (0 : Monomial J) a b
  map_smul' c a := by
    apply Subtype.ext
    funext σ
    apply Subtype.ext
    exact (Finsupp.smul_single _ _ _).symm

end Baxter.XYZ.Cech
