/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPerron
import Baxter.XYZColourCrystalPhase
import Baxter.XYZColourPrimitiveDeformed

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

abbrev BalancedCut (k : ℕ) [NeZero (3*k)] := PopulationRows (3*k) (fun _ => k)

def crystallineCut (k : ℕ) [NeZero (3*k)] (a : Fin 3) : BalancedCut k :=
  ⟨phaseWord k a,funext (phaseWord_balanced k a)⟩

def balancedCutEquiv (k : ℕ) [NeZero (3*k)] : BalancedWord k ≃ BalancedCut k where
  toFun w := ⟨zrow w.val,funext fun d => (zrow_count w.val d).trans (w.property d)⟩
  invFun w := ⟨w.val ∘ ZMod.finEquiv (3*k),fun d => by
    rw [←zrow_count]
    have e : zrow (w.val ∘ ZMod.finEquiv (3*k))=w.val := by funext j; simp [zrow]
    rw [e]
    exact congrFun w.property d⟩
  left_inv w := Subtype.ext (by funext i; simp [zrow])
  right_inv w := Subtype.ext (by funext i; simp [zrow])

private theorem pow_compare {S : Type*} [Fintype S] [DecidableEq S] {A B : Matrix S S ℝ}
    (an : ∀ i j,0≤A i j) (ab : ∀ i j,A i j≤B i j) (n : ℕ) :
    ∀ i j,0≤(A^n) i j ∧ (A^n) i j≤(B^n) i j := by
  classical
  induction n with
  | zero =>
    intro i j
    simp only [pow_zero,le_refl,and_true,Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    intro i j
    simp only [pow_succ',Matrix.mul_apply]
    exact ⟨Finset.sum_nonneg (fun t _ => mul_nonneg (an i t) (ih t j).1),
      Finset.sum_le_sum fun t _ => mul_le_mul (ab i t) (ih t j).2 (ih t j).1 ((an i t).trans (ab i t))⟩

/-- Each fixed cut returns with at least a positive constant times q^y
once y exceeds the exponent of a positive power of the transfer. -/
private theorem positive_return {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ)
    (an : ∀ i j,0≤A i j) {p : ℕ} (ap : ∀ i j,0<(A^p) i j) {q : ℝ} (qp : 0<q)
    {v : S → ℝ} (vp : ∀ i,0<v i) (ev : A *ᵥ v=q • v) (a : S) :
    ∃ C : ℝ,0<C ∧ ∀ y,p≤y → C*q^y≤(A^y) a a := by
  classical
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ (fun j => (A^p) j a/v j) ⟨a,Finset.mem_univ _⟩
  let c := (A^p) t a/v t
  have cp : 0<c := div_pos (ap t a) (vp t)
  refine ⟨c*v a/q^p,div_pos (mul_pos cp (vp a)) (pow_pos qp _),fun y hy => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hy
  have powe := congrFun (Perron.eigen_power A q v ev n) a
  change (∑ j,(A^n) a j*v j)=q^n*v a at powe
  have coeff (j : S) : c*v j≤(A^p) j a := (le_div_iff₀ (vp j)).mp (ht j (Finset.mem_univ _))
  calc
    _ = (∑ j,(A^n) a j*v j)*c := by rw [powe,pow_add]; field_simp
    _ = ∑ j,(A^n) a j*(c*v j) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j,(A^n) a j*(A^p) j a := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (coeff j) (pow_compare (B:=A) an (fun _ _ => le_rfl) n a j).1
    _ = _ := by rw [Nat.add_comm p n,pow_add,Matrix.mul_apply]

/-- The unweighted cylinder with the chosen incoming and outgoing
ordered crystalline row has the exponential lower bound supplied by a
positive eigenvector of the deformed balanced matrix. -/
theorem crystalline_cylinder_lower (k : ℕ) [NeZero (3*k)] (hk : 0<k) {s : ℝ} (hs : 0<s) (h1 : s≤1)
    (q : ℝ) (qp : 0<q) (v : BalancedCut k → ℝ) (vp : ∀ i,0<v i)
    (ev : crystalPopulation (3*k) (fun _ => k) s *ᵥ v=q • v) (a : Fin 3) :
    ∃ C : ℝ,0<C ∧ ∃ p,∀ y,p≤y → C*q^y≤((colourTransfer (3*k)^y) (phaseWord k a) (phaseWord k a):ℝ) := by
  classical
  let A := crystalPopulation (3*k) (fun _ => k) s
  let K := populationTransfer (3*k) (fun _ => k)
  let B : Matrix (BalancedCut k) (BalancedCut k) ℝ := (Nat.castRingHom ℝ).mapMatrix K
  have bounds (i j : BalancedCut k) : 0≤A i j ∧ A i j≤B i j :=
    ⟨(mul_nonneg (pow_nonneg hs.le _) (Nat.cast_nonneg _)).trans (crystal_bounds hs.le h1 _ i.val j.val).1,
      (crystal_bounds hs.le h1 _ i.val j.val).2⟩
  obtain ⟨p,_,pos⟩ := crystal_population_primitive (3*k) (fun _ => k) (fun _ => hk) hs h1
  let b := crystallineCut k a
  obtain ⟨C,Cp,lower⟩ := positive_return A (fun i j => (bounds i j).1) pos qp vp ev b
  refine ⟨C,Cp,p,fun y hy => (lower y hy).trans ?_⟩
  have mono := (pow_compare (fun i j => (bounds i j).1) (fun i j => (bounds i j).2) y b b).2
  calc
    _ ≤ (B^y) b b := mono
    _ = ((K^y) b b:ℝ) := by
      change (((Nat.castRingHom ℝ).mapMatrix K)^y) b b=_
      rw [←map_pow]; rfl
    _ = _ := congrArg (Nat.cast : ℕ → ℝ) (populationTransfer_power _ _ y b b)

end Baxter.XYZ.Honeycomb

