/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZQuantumMeasurements
import Baxter.XYZPlaneExchange

noncomputable section
open Matrix
open scoped ComplexOrder Classical
set_option maxHeartbeats 800000
namespace Baxter.XYZ

/-- Partition arbitrary finite tensor positions into the chosen sites and
their spectators, retaining the order of the chosen sites. -/
def wordSplit {I J : Type*} (e : I ↪ J) : Word J ≃ Word I × Word {j : J // j ∉ Set.range e} := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ => Bool)).trans
    ((Equiv.arrowCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl Bool)).prodCongr (Equiv.refl _))

theorem wordSplit_apply {I J : Type*} (e : I ↪ J) (w : Word J) :
    wordSplit e w = (w ∘ e, fun j => w j.val) := rfl

/-- Sum over the spectator bits using the finite enumeration induced by the ambient index set. -/
def spectatorSum {I J : Type*} [Fintype J] (e : I ↪ J)
    (f : Word {j : J // j ∉ Set.range e} → ℂ) : ℂ := ∑ t, f t

/-- Ordinary partial trace of a density matrix over the spectator bits. -/
def partialDensity {I J : Type*} [Fintype J] (e : I ↪ J) (D : Matrix (Word J) (Word J) ℂ) :
    Matrix (Word I) (Word I) ℂ :=
  of fun a b => spectatorSum e fun t => D ((wordSplit e).symm (a,t)) ((wordSplit e).symm (b,t))

/-- A state of an infinite set of qubits as its consistent density matrices on
all finite ordered cylinders. All positivity and normalization conditions use
the full finite matrix algebras. -/
structure InfiniteSpinState (A : Type) where
  density : ∀ {I : Type} [Fintype I] [DecidableEq I], (I ↪ A) → Matrix (Word I) (Word I) ℂ
  positive : ∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ A), (density f).PosSemidef
  normalized : ∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ A), (density f).trace=1
  consistent : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : J ↪ A) (e : I ↪ J), density (e.trans f)=partialDensity e (density f)

def patchSites (R : Finset Plane) (k : ℕ) : (R × Fin k) ↪ (Plane × Fin k) :=
  (Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)

/-- On the symmetric-constituent spin space, the support of each local
density matrix is killed by every shifted physical triangle in the region. -/
def InfiniteFrustrationFree {k : ℕ} (ω : InfiniteSpinState (Plane × Fin k)) (z : ℝ) :=
  ∀ R : Finset Plane, ∀ t, PlaneLocal R z (fun s => ω.density (patchSites R k) s t)

theorem tensor_trace {I : Type*} [Fintype I] [DecidableEq I] (D : I → Matrix Bool Bool ℂ) :
    (siteTensor D).trace = ∏ i, (D i).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,siteTensor,Matrix.of_apply,Fintype.prod_sum]

private theorem tensor_split {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (D : J → Matrix Bool Bool ℂ) (x y : Word J) :
    siteTensor D x y = siteTensor (D ∘ e) (x ∘ e) (y ∘ e) *
      (∏ j : {j : J // j ∉ Set.range e}, D j (x j) (y j)) := by
  classical
  change (∏ j, D j (x j) (y j)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e)]
  congr 1
  letI : Fintype (Set.range e) := Subtype.fintype _
  exact (Equiv.prod_comp e.toEquivRange (fun j => D j.val (x j.val) (y j.val))).symm

private theorem normalized_diagonal {S : Type*} [Fintype S] [DecidableEq S]
    (D : S → Matrix Bool Bool ℂ) (hD : ∀ j, (D j).trace=1) :
    (∑ t : Word S, ∏ j, D j (t j) (t j))=1 := by
  calc
    _ = (siteTensor D).trace := rfl
    _ = ∏ j, (D j).trace := tensor_trace D
    _ = 1 := by simp only [hD,Finset.prod_const_one]

private theorem split_components {I J : Type*} (e : I ↪ J) (a : Word I)
    (t : Word {j : J // j ∉ Set.range e}) :
    let w := (wordSplit e).symm (a,t)
    (w ∘ e, fun j : {j : J // j ∉ Set.range e} => w j.val) = (a,t) :=
  (wordSplit_apply e _).symm.trans ((wordSplit e).apply_symm_apply (a,t))

private theorem sameUniverse {S : Type*} (p q : Fintype S) :
    @Finset.univ S p = @Finset.univ S q := congrArg (@Finset.univ S) (Subsingleton.elim p q)

private def spectatorProduct {I J : Type*} [Fintype J] (e : I ↪ J)
    (D : J → Matrix Bool Bool ℂ) (t : Word {j : J // j ∉ Set.range e}) : ℂ :=
  ∏ j, D j.val (t j) (t j)

private theorem spectator_normalized {I J : Type*} [Fintype J] (e : I ↪ J)
    (D : J → Matrix Bool Bool ℂ) (hD : ∀ j, (D j).trace=1) :
    spectatorSum e (spectatorProduct e D) = 1 :=
  normalized_diagonal (fun j : {j : J // j ∉ Set.range e} => D j.val) (fun j => hD j.val)

private theorem spectator_mul {I J : Type*} [Fintype J] (e : I ↪ J) (c : ℂ)
    (v : Word {j : J // j ∉ Set.range e} → ℂ) :
    spectatorSum e (fun t => c*v t) = c*spectatorSum e v :=
  (Finset.mul_sum ..).symm

private theorem split_tensor_entry {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (D : J → Matrix Bool Bool ℂ) (a b : Word I) (t : Word {j : J // j ∉ Set.range e}) :
    siteTensor D ((wordSplit e).symm (a,t)) ((wordSplit e).symm (b,t)) =
      siteTensor (D ∘ e) a b * spectatorProduct e D t := by
  have left (v : Word I) : (wordSplit e).symm (v,t) ∘ e=v := congrArg Prod.fst (split_components e v t)
  rw [tensor_split e,left,left]
  apply congrArg (_ * ·)
  unfold spectatorProduct
  exact Finset.prod_congr (sameUniverse _ _)
    (fun j _ => congrArg₂ (D j.val)
    (congrFun (congrArg Prod.snd (split_components e a t)) j)
    (congrFun (congrArg Prod.snd (split_components e b t)) j))

private theorem split_tensor_sum {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (D : J → Matrix Bool Bool ℂ) (a b : Word I) (hD : ∀ j, (D j).trace=1) :
    spectatorSum e (fun t => siteTensor D ((wordSplit e).symm (a,t)) ((wordSplit e).symm (b,t))) =
      siteTensor (D ∘ e) a b := by
  calc
    _ = spectatorSum e (fun t => siteTensor (D ∘ e) a b * spectatorProduct e D t) :=
      congrArg (spectatorSum e) (funext (split_tensor_entry e D a b))
    _ = siteTensor (D ∘ e) a b * spectatorSum e (spectatorProduct e D) := spectator_mul e _ _
    _ = siteTensor (D ∘ e) a b := by rw [spectator_normalized e D hD,mul_one]

theorem partial_tensor {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (D : J → Matrix Bool Bool ℂ) (hD : ∀ j, (D j).trace=1) :
    partialDensity e (siteTensor D) = siteTensor (D ∘ e) := by
  apply Matrix.ext
  intro a b
  simp only [partialDensity, Matrix.of_apply]
  exact split_tensor_sum e D a b hD

/-- Every assignment of physical one-site density matrices defines a
consistent normalized state on all finite subsets of an arbitrary lattice. -/
def infiniteProductState {A : Type} (D : A → Matrix Bool Bool ℂ) (hP : ∀ j, (D j).PosSemidef)
    (hT : ∀ j, (D j).trace=1) : InfiniteSpinState A where
  density f := siteTensor (D ∘ f)
  positive f := siteTensor_positive _ (fun i => hP (f i))
  normalized f := by simp [tensor_trace,hT]
  consistent f e := (partial_tensor e (D ∘ f) (fun i => hT (f i))).symm

end Baxter.XYZ
