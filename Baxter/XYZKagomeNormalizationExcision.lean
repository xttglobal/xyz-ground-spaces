/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Submodule

/-! Finite-module gluing from finite-order local approximation. The
normalization of a finite union of closed colouring components is a
finite module over its affine coordinate ring, so Krull intersection
detects exactly which component tuples come from that ring. -/
noncomputable section
namespace Baxter.XYZ.Collision

variable {R B : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup B] [Module R B]
  [Module.Finite R B]

private abbrev LocalCokernel (W : Submodule R B) (P : Ideal R) [P.IsPrime] :=
  LocalizedModule P.primeCompl (B ⧸ W)

private def localizedClass (W : Submodule R B) (P : Ideal R) [P.IsPrime] : B →ₗ[R] LocalCokernel W P :=
  (LocalizedModule.mkLinearMap P.primeCompl (B ⧸ W)).comp W.mkQ

/-- Finite approximation at all closed points suffices for one global
preimage. No uniform jet order or choice of compatible approximations
is needed. -/
theorem submodule_mem_iff_local_approximation (W : Submodule R B) (b : B) :
    b∈W ↔ ∀ (P : Ideal R) (_ : P.IsMaximal) (n : ℕ),
      localizedClass W P b ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime P))^n •
          (⊤ : Submodule (Localization.AtPrime P) (LocalCokernel W P)) := by
  constructor
  · intro h P hP n
    have hq : W.mkQ b=0 := Submodule.Quotient.mk_eq_zero W |>.mpr h
    change LocalizedModule.mkLinearMap _ _ (W.mkQ b) ∈ _
    rw [hq,map_zero]
    exact Submodule.zero_mem _
  · intro h
    apply (Submodule.Quotient.mk_eq_zero W).mp
    apply Module.eq_zero_of_localization_maximal (fun P _ => LocalCokernel W P)
      (fun P _ => LocalizedModule.mkLinearMap P.primeCompl (B ⧸ W))
    intro P hP
    let m := IsLocalRing.maximalIdeal (Localization.AtPrime P)
    have ht : localizedClass W P b ∈ ⨅ n : ℕ, m^n • (⊤ : Submodule _ (LocalCokernel W P)) :=
      (Submodule.mem_iInf _).mpr (h P hP)
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing m Ideal.IsPrime.ne_top'] at ht
    exact ht

variable {ι : Type*} [Finite ι]

def componentDiagonal (I : ι → Ideal R) : R →ₗ[R] ((i : ι) → R ⧸ I i) :=
  LinearMap.pi (fun i => (Algebra.linearMap R (R ⧸ I i)))

/-- The simultaneous congruence problem for the finite family of component
ideals. One common polynomial exists precisely when the local finite jets
vanish in the cokernel of the diagonal. -/
theorem component_gluing_iff (I : ι → Ideal R) (b : (i : ι) → R ⧸ I i) :
    (∃ r : R, ∀ i, Ideal.Quotient.mk (I i) r=b i) ↔
      ∀ (P : Ideal R) (_ : P.IsMaximal) (n : ℕ),
        localizedClass (componentDiagonal I).range P b ∈
          (IsLocalRing.maximalIdeal (Localization.AtPrime P))^n •
            (⊤ : Submodule (Localization.AtPrime P) _) := by
  rw [←submodule_mem_iff_local_approximation]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r,funext hr⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,congrFun hr⟩

/-- Congruences only need to be tested on components incident to the
closed point. The tests use ordinary (unlocalized) polynomial ideals. -/
theorem component_congruences (I : ι → Ideal R) (f : ι → R)
    (h : ∀ (P : Ideal R) (_ : P.IsMaximal) (n : ℕ), ∃ r : R,
      ∀ i, I i ≤ P → f i-r ∈ I i ⊔ P^n) :
    ∃ r : R, ∀ i, Ideal.Quotient.mk (I i) r=Ideal.Quotient.mk (I i) (f i) := by
  classical
  letI := Fintype.ofFinite ι
  apply (component_gluing_iff I _).mpr
  intro P hP n
  obtain ⟨r,hr⟩ := h P hP n
  have all (i : ι) : f i-r ∈ I i ⊔ P^n := by
    by_cases hi : I i ≤ P
    · exact hr i hi
    · have htop : I i ⊔ P = ⊤ := hP.out.2 _ (lt_of_le_of_ne le_sup_right
        (fun eq => hi (le_sup_left.trans eq.ge)))
      rw [Ideal.sup_pow_eq_top htop]
      trivial
  choose a ha b hb hab using fun i => Submodule.mem_sup.mp (all i)
  let W := (componentDiagonal I).range
  let L := localizedClass W P
  let v (i : ι) : (j : ι) → R ⧸ I j := Pi.single i 1
  have split : (fun i => Ideal.Quotient.mk (I i) (f i)) =
      componentDiagonal I r + ∑ i, b i • v i := by
    funext i
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · change Ideal.Quotient.mk (I i) (f i)=Ideal.Quotient.mk (I i) r+b i • Pi.single (M:=fun j => R ⧸ I j) i 1 i
      rw [Pi.single_eq_same,Algebra.smul_def,mul_one]
      have h' := congrArg (Ideal.Quotient.mk (I i)) (hab i)
      have ha' := Ideal.Quotient.eq_zero_iff_mem.mpr (ha i)
      simp only [map_add,map_sub,ha',zero_add] at h'
      change Ideal.Quotient.mk (I i) (f i)=Ideal.Quotient.mk (I i) r+Ideal.Quotient.mk (I i) (b i)
      linear_combination -h'
    · intro j _ hji
      change b j • Pi.single (M:=fun j => R ⧸ I j) j 1 i=0
      rw [Pi.single_eq_of_ne hji.symm,smul_zero]
    · simp
  have zero : L (componentDiagonal I r)=0 := by
    have hq : W.mkQ (componentDiagonal I r)=0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr ⟨r,rfl⟩
    change LocalizedModule.mkLinearMap _ _ (W.mkQ _)=0
    rw [hq,map_zero]
  change L _ ∈ _
  rw [split,map_add,zero,zero_add,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,←IsScalarTower.algebraMap_smul (Localization.AtPrime P) (b i) (L (v i))]
  apply Submodule.smul_mem_smul _ Submodule.mem_top
  change b i ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime P)^n).under R
  rw [IsLocalization.AtPrime.under_maximalIdeal_pow P]
  exact hb i

end Baxter.XYZ.Collision
