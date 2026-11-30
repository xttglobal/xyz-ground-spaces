/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision

def quadrics (n : ℕ) : Ideal (MvPolynomial (Fin n) Disc) :=
  Ideal.span (Set.range fun i : Fin n => MvPolynomial.X i ^ 2 - MvPolynomial.C (PowerSeries.X^2))

private def branchEval (n : ℕ) : MvPolynomial (Fin n) Disc →ₐ[Disc] (Mask n → Disc) :=
  MvPolynomial.aeval coordinate

private theorem vanishes (n : ℕ) : quadrics n ≤ RingHom.ker (branchEval n).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply RingHom.mem_ker.mpr
  change MvPolynomial.aeval coordinate (MvPolynomial.X i ^ 2 - MvPolynomial.C (PowerSeries.X^2)) = (0:Mask n → Disc)
  simp only [map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero]
  simpa only [pow_two,Algebra.smul_def,mul_one,map_mul] using coordinate_square i

def branchEmbedding (n : ℕ) : (MvPolynomial (Fin n) Disc ⧸ quadrics n) →ₐ[Disc] (Mask n → Disc) :=
  Ideal.Quotient.liftₐ _ (branchEval n) fun _ hp => RingHom.mem_ker.mp (vanishes n hp)

private theorem squareFreeReduction (n : ℕ) (f : MvPolynomial (Fin n) Disc ⧸ quadrics n) :
    ∃ g : Mask n → Disc, ∑ b, g b • ∏ i ∈ support b, Ideal.Quotient.mk (quadrics n) (MvPolynomial.X i) = f := by
  let Q := MvPolynomial (Fin n) Disc ⧸ quadrics n
  let Y (i : Fin n) : Q := Ideal.Quotient.mk (quadrics n) (MvPolynomial.X i)
  let m (s : Finset (Fin n)) := ∏ i ∈ s, Y i
  let V := Submodule.span Disc (Set.range m)
  have mem (s : Finset (Fin n)) : m s ∈ V := Submodule.subset_span ⟨s,rfl⟩
  have sq (i : Fin n) : Y i * Y i = (PowerSeries.X^2 : Disc) • (1:Q) := by
    have h : MvPolynomial.X i ^ 2 - MvPolynomial.C (PowerSeries.X^2) ∈ quadrics n := Ideal.subset_span ⟨i,rfl⟩
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_sub,map_pow,sub_eq_zero,pow_two] at he
    calc
      _ = algebraMap Disc Q (PowerSeries.X^2) := he
      _ = _ := Algebra.algebraMap_eq_smul_one _
  have stable (i : Fin n) {v : Q} (hv : v ∈ V) : Y i*v ∈ V := by
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨s,rfl⟩ := hu
      by_cases hi : i ∈ s
      · have he : m s = Y i * m (s.erase i) := (Finset.mul_prod_erase s Y hi).symm
        rw [he,← mul_assoc,sq,smul_mul_assoc,one_mul]
        exact V.smul_mem _ (mem _)
      · have he : m (insert i s) = Y i * m s := Finset.prod_insert hi
        exact he ▸ mem _
    | zero => simp
    | add u v _ _ hu hv => simpa [mul_add] using V.add_mem hu hv
    | smul c v _ hv => simpa [mul_smul_comm] using V.smul_mem c hv
  have hf : f ∈ V := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective f
    induction p using MvPolynomial.induction_on with
    | C c =>
      change algebraMap Disc Q c ∈ V
      rw [Algebra.algebraMap_eq_smul_one]
      simpa [m] using V.smul_mem c (mem ∅)
    | add p q hp hq => simpa using V.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      change Ideal.Quotient.mk (quadrics n) p * Y i ∈ V
      exact (mul_comm (Y i) (Ideal.Quotient.mk (quadrics n) p)) ▸ stable i hp
  have hs : Function.Surjective (@support n) := fun s => ⟨fun i => decide (i ∈ s),by ext; simp [support]⟩
  change f ∈ Submodule.span Disc (Set.range m) at hf
  rw [← hs.range_comp m,Submodule.mem_span_range_iff_exists_fun] at hf
  exact hf

/-- No extra equations, including nilpotent ones, occur in the cycle quadratic
presentation. Evaluating the commuting square relations on the sign branches
embeds their quotient into the product of formal discs. -/
theorem branchEmbedding_injective (n : ℕ) : Function.Injective (branchEmbedding n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨g,hg⟩ := squareFreeReduction n f
  have he : restrictMonomials n g = branchEmbedding n f := by
    rw [← hg,map_sum]
    funext e
    simp only [restrictMonomials,fourier,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
      Finset.sum_apply,map_smul,map_prod,branchEmbedding,Ideal.Quotient.liftₐ_apply,
      Ideal.Quotient.lift_mk,AlgHom.coe_toRingHom,branchEval,MvPolynomial.aeval_X,Pi.smul_apply,Finset.prod_apply]
    apply Finset.sum_congr rfl
    intro b _
    change _ = g b * (∏ i ∈ support b, coordinate i e)
    have h : ∏ i ∈ support b, coordinate i e = character e b • (PowerSeries.X : Disc)^(support b).card := by
      have hx := restrict_eq_single b e
      exact hx
    rw [h,PowerSeries.smul_eq_C_mul,PowerSeries.smul_eq_C_mul]
    ring
  have hz : g = 0 := restrict_injective n (he.trans (hf.trans (map_zero _).symm))
  simp [hz] at hg
  exact hg.symm

theorem branchEmbedding_range (n : ℕ) : (branchEmbedding n).range = localRing n := by
  rw [localRing,← MvPolynomial.aeval_range]
  ext v
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨Ideal.Quotient.mk _ p,rfl⟩

/-- The completed cycle-quadratic presentation is isomorphic over the base
disc to the local subalgebra of branch functions. -/
def collisionPresentation (n : ℕ) :
    (MvPolynomial (Fin n) Disc ⧸ quadrics n) ≃ₐ[Disc] localRing n :=
  (AlgEquiv.ofInjective _ (branchEmbedding_injective n)).trans
    (Subalgebra.equivOfEq _ _ (branchEmbedding_range n))

/-- The local algebra is finite free over the common disc, with one coefficient
for every square-free monomial in the other cycle coordinates. -/
def squareFreeBasis (n : ℕ) : (Mask n → Disc) ≃ₗ[Disc] localRing n := by
  let T : (Mask n → Disc) →ₗ[Disc] localRing n :=
    { toFun := fun f => ⟨restrictMonomials n f,by
        change restrictMonomials n f ∈ (localRing n).toSubmodule.restrictScalars ℂ
        rw [← range_restrict]
        exact ⟨f,rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun r f => by
        apply Subtype.ext
        funext e
        change restrictMonomials n (r • f) e = r * restrictMonomials n f e
        simp only [restrictMonomials,fourier,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
          Pi.smul_apply,smul_eq_mul,PowerSeries.smul_eq_C_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring }
  apply LinearEquiv.ofBijective T
  constructor
  · intro f g h
    exact restrict_injective n (congrArg Subtype.val h)
  · rintro ⟨f,hf⟩
    change f ∈ (localRing n).toSubmodule.restrictScalars ℂ at hf
    rw [← range_restrict] at hf
    obtain ⟨g,hg⟩ := hf
    exact ⟨g,Subtype.ext hg⟩

end Baxter.XYZ.Collision
