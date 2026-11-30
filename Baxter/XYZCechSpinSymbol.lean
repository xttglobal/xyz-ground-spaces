/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechPhysicalOrigin

noncomputable section
namespace Baxter.XYZ.Cech

variable {J : Type}

def closedWord (k : Monomial J) (j : J) : Bool := decide (k j = 1)

theorem closedWord_left (w : Word J) : closedWord (wordPower w) = w := by
  funext j
  cases h : w j <;> simp [closedWord,wordPower,h]

theorem wordPower_injective : Function.Injective (wordPower (J := J)) :=
  fun _ _ he => (closedWord_left _).symm.trans ((congrArg closedWord he).trans (closedWord_left _))

theorem bit_box : closedBox (fun _ : J => 1) = Set.range wordPower := by
  ext k
  constructor
  · intro h
    refine ⟨closedWord k,?_⟩
    funext j
    have hj := h j
    change 0≤k j ∧ k j≤1 at hj
    simp [closedWord,wordPower]
    split <;> omega
  · rintro ⟨w,rfl⟩ j
    cases h : w j <;> simp [wordPower,h]

variable [Fintype J] [DecidableEq J]

def spinSection (b : Word J → ℂ) : Laurent J :=
  ∑ w, b w • Finsupp.single (wordPower w) 1

theorem spinSection_supported (b : Word J → ℂ) :
    spinSection b ∈ Supported (closedBox (fun _ : J => 1)) := by
  unfold spinSection
  apply Submodule.sum_mem
  intro w _
  apply Submodule.smul_mem
  apply Finsupp.single_mem_supported
  rw [bit_box]
  exact ⟨w,rfl⟩

theorem spinSection_coeff (b : Word J → ℂ) (v : Word J) :
    spinSection b (wordPower v)=b v := by
  classical
  simp only [spinSection,Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.single_apply,
    wordPower_injective.eq_iff,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem spinSection_recovers (f : Supported (closedBox (fun _ : J => 1))) :
    spinSection (fun w => f.val (wordPower w))=f.val := by
  ext k
  by_cases hk : k ∈ closedBox (fun _ : J => 1)
  · obtain ⟨v,rfl⟩ := ((bit_box (J:=J)) ▸ hk : k ∈ Set.range wordPower)
    exact spinSection_coeff _ v
  · rw [(Finsupp.mem_supported' ℂ _).mp (spinSection_supported _) k hk,
      (Finsupp.mem_supported' ℂ _).mp f.property k hk]

theorem symbol_spinSection (b : Word J → ℂ) :
    physicalSymbol (spinSection b)=∑ w, b w • LinearMap.proj w := by
  simp only [spinSection,map_sum,map_smul,physicalSymbol_word]

theorem symbol_coeff (f : Supported (closedBox (fun _ : J => 1))) (w : Word J) :
    physicalSymbol f.val ((Pi.basisFun ℂ (Word J)) w) = f.val (wordPower w) := by
  classical
  conv_lhs => rw [←spinSection_recovers f,symbol_spinSection]
  simp [LinearMap.sum_apply,Pi.single_apply]

/-- The ambient Čech spin-weight-one sections give the complete physical
covector space, in the same word coordinates as the trilinear relations. -/
def physicalSections : Supported (closedBox (fun _ : J => 1)) ≃ₗ[ℂ] Module.Dual ℂ (Word J → ℂ) := by
  classical
  apply LinearEquiv.ofBijective (physicalSymbol.domRestrict _)
  constructor
  · intro f g he
    apply Subtype.ext
    rw [←spinSection_recovers f,←spinSection_recovers g]
    congr 1
    funext w
    exact (symbol_coeff f w).symm.trans ((congrArg (fun l : Module.Dual ℂ (Word J → ℂ) =>
      l ((Pi.basisFun ℂ (Word J)) w)) he).trans (symbol_coeff g w))
  · intro l
    let b := fun w => l ((Pi.basisFun ℂ (Word J)) w)
    refine ⟨⟨spinSection b,spinSection_supported b⟩,?_⟩
    apply (Pi.basisFun ℂ (Word J)).ext
    intro w
    exact (symbol_coeff ⟨_,spinSection_supported b⟩ w).trans (spinSection_coeff b w)

end Baxter.XYZ.Cech
