/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechRows

/-! The exterior differential on all subset summands of the ambient
Čech--Koszul complex. The linear maps are the physical trilinears
with the signed insertion position in the exterior basis. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {ι : Type} [Fintype ι] [LinearOrder ι]

def insertionSign (s : Finset ι) (i : ι) : ℂ := (-1) ^ (s.filter (· < i)).card

omit [Fintype ι] in
private theorem insertionSign_pair (s : Finset ι) {i j : ι} (hi : i∉s) (hj : j∉s) (hne : i≠j) :
    insertionSign s i * insertionSign (insert i s) j +
      insertionSign s j * insertionSign (insert j s) i = 0 := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · simp [insertionSign,Finset.filter_insert,hi,hij,not_lt.mpr hij.le,pow_succ]
    ring
  · simp [insertionSign,Finset.filter_insert,hj,hji,not_lt.mpr hji.le,pow_succ]
    ring

structure SubsetRows (ι : Type) [DecidableEq ι] where
  term : Finset ι → ModuleCat.{0} ℂ
  row (s : Finset ι) (i : ι) (hi : i∉s) : term (insert i s) →ₗ[ℂ] term s
  commute (s : Finset ι) {i j : ι} (hi : i∉s) (hj : j∉s) (hne : i≠j)
    (v : ∀ t, term t) :
    row s i hi (row (insert i s) j (by simp [hne.symm,hj]) (v _)) =
    row s j hj (row (insert j s) i (by simp [hne,hi]) (v _))

namespace SubsetRows

variable (K : SubsetRows ι)

abbrev family := (s : Finset ι) → K.term s

def summand (s : Finset ι) (i : ι) : K.family →ₗ[ℂ] K.term s :=
  if hi : i∈s then 0 else insertionSign s i • (K.row s i hi).comp (LinearMap.proj (insert i s))

def boundary : K.family →ₗ[ℂ] K.family :=
  LinearMap.pi (fun s => ∑ i, K.summand s i)

theorem boundary_apply (s : Finset ι) (v : K.family) :
    K.boundary v s = ∑ i, K.summand s i v := by simp [boundary,LinearMap.sum_apply]

private def twice (s : Finset ι) (v : K.family) (ij : ι × ι) : K.term s :=
  K.summand s ij.1 (fun t => K.summand t ij.2 v)

omit [Fintype ι] in
private theorem twice_swap (s : Finset ι) (v : K.family) (i j : ι) :
    K.twice s v (i,j) + K.twice s v (j,i) = 0 := by
  have yes (s : Finset ι) (a : ι) (h : a∈s) (w : K.family) : K.summand s a w=0 := by
    unfold summand; rw [dif_pos h]; rfl
  have no (s : Finset ι) (a : ι) (h : a∉s) (w : K.family) :
      K.summand s a w=insertionSign s a • K.row s a h (w (insert a s)) := by
    unfold summand; rw [dif_neg h]; rfl
  unfold twice
  by_cases hi : i∈s
  · rw [yes s i hi,zero_add]
    by_cases hj : j∈s
    · rw [yes s j hj]
    · rw [no s j hj,yes _ i (Finset.mem_insert_of_mem hi),map_zero,smul_zero]
  by_cases hj : j∈s
  · rw [yes s j hj,add_zero,no s i hi,yes _ j (Finset.mem_insert_of_mem hj),map_zero,smul_zero]
  by_cases hij : i=j
  · subst j
    simp only [no s i hi,yes (insert i s) i (Finset.mem_insert_self ..),map_zero,smul_zero,add_zero]
  have hn : i≠j := hij
  have hj' : j∉insert i s := by simp [hn.symm,hj]
  have hi' : i∉insert j s := by simp [hn,hi]
  rw [no s i hi,no s j hj,no _ j hj',no _ i hi',map_smul,map_smul,smul_smul,smul_smul]
  rw [K.commute s hi hj hij v,←add_smul,insertionSign_pair s hi hj hij,zero_smul]

theorem boundary_square (v : K.family) : K.boundary (K.boundary v) = 0 := by
  classical
  funext s
  have hsum : K.boundary v = ∑ j, (fun t => K.summand t j v) := by
    funext t
    rw [K.boundary_apply,Finset.sum_apply]
  rw [K.boundary_apply,hsum]
  simp only [map_sum]
  change (∑ i, ∑ j, K.twice s v (i,j)) = 0
  rw [←Fintype.sum_prod_type]
  apply Finset.sum_ninvolution Prod.swap
  · rintro ⟨i,j⟩
    exact K.twice_swap s v i j
  · rintro ⟨i,j⟩ h hfix
    have hj : j=i := congrArg Prod.fst hfix
    subst j
    exact h (by by_cases hi : i∈s <;> simp [twice,summand,hi])
  · intro _; exact Finset.mem_univ _
  · intro _; rfl

end SubsetRows

variable {n x y : ℕ} (e : Fin n ≃ Edge x y)
variable {k : ℕ} (index : Fin k → (Cell x y × Bool) × Bool)

def spinTwist (s : Finset (Fin k)) (i : Fin n) : ℤ :=
  1-∑ a ∈ s,(rowWidth e (index a).1 i : ℤ)

theorem spinTwist_insert (s : Finset (Fin k)) (a : Fin k) (ha : a∉s) :
    spinTwist e index s = addPowers (spinTwist e index (insert a s)) (rowWidth e (index a).1) := by
  funext i
  simp only [spinTwist,addPowers,Finset.sum_insert ha]
  ring

private theorem family_square {α : Type*} (t : α → LaurentIndex n) (l : ∀ a,(laurentColumn (t a)).space)
    (a b : α) (eq : a=b) (z : ℂ) (u v : Cell x y × Bool) (p q : Bool)
    (du dv d' : LaurentIndex n) (hu : du=addPowers (t a) (rowWidth e u))
    (hv : dv=addPowers (t b) (rowWidth e v)) (hu' : d'=addPowers dv (rowWidth e u))
    (hv' : d'=addPowers du (rowWidth e v)) :
    rowBetween e z v q du d' hv' (rowBetween e z u p (t a) du hu (l a)) =
      rowBetween e z u p dv d' hu' (rowBetween e z v q (t b) dv hv (l b)) := by
  subst b
  exact rowBetween_commute e z v u q p (t a) dv du d' hv hu hv' hu' (l a)

abbrev physicalSubsetRows (z : ℂ) : SubsetRows (Fin k) where
  term s := (laurentColumn (spinTwist e index s)).space
  row s a ha := rowBetween e z (index a).1 (index a).2 _ _ (spinTwist_insert e index s a ha)
  commute s i j hi hj hne v := family_square e (spinTwist e index) v _ _ (Finset.insert_comm j i s)
    z (index j).1 (index i).1 (index j).2 (index i).2 _ _ _
    (spinTwist_insert e index _ j (by simp [hne.symm,hj]))
    (spinTwist_insert e index _ i (by simp [hne,hi]))
    (spinTwist_insert e index s j hj) (spinTwist_insert e index s i hi)

end Baxter.XYZ.Cech
