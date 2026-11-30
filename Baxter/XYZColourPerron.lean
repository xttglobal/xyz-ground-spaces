/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBalancedRadius
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb.Perron

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem eigen_power (A : Matrix S S ℝ) (q : ℝ) (v : S → ℝ)
    (h : A *ᵥ v=q • v) (m : ℕ) : A^m *ᵥ v=q^m • v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',←Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,h,smul_smul,pow_succ]

/-- A nonnegative eigenvector of a matrix with a positive power has strictly
positive coordinates. -/
theorem positive (A : Matrix S S ℝ) {p : ℕ} (hp : ∀ i j,0<(A^p) i j)
    {q : ℝ} (hq : 0<q) {v : S → ℝ} (h : A *ᵥ v=q • v) (hn : ∀ i,0≤v i) (hv : v≠0) :
    ∀ i,0<v i := by
  obtain ⟨j,hj⟩ : ∃ j,v j≠0 := by contrapose! hv; exact funext hv
  intro i
  have e := congrFun (eigen_power A q v h p) i
  change (∑ t,(A^p) i t*v t)=q^p*v i at e
  have hz : 0<∑ t,(A^p) i t*v t := Finset.sum_pos'
    (fun t _ => mul_nonneg (hp i t).le (hn t)) ⟨j,Finset.mem_univ _,mul_pos (hp i j) (lt_of_le_of_ne (hn j) hj.symm)⟩
  exact pos_of_mul_pos_right (e ▸ hz) (pow_nonneg hq.le _)

/-- Real eigenvectors at a positive eigenvector's eigenvalue are all
proportional to that vector. -/
theorem eigenline [Nonempty S] (A : Matrix S S ℝ) {p : ℕ} (hp : ∀ i j,0<(A^p) i j)
    {q : ℝ} (hq : 0<q) {v u : S → ℝ} (vh : A *ᵥ v=q • v) (vp : ∀ i,0<v i)
    (uh : A *ᵥ u=q • u) : ∃ c : ℝ,u=c • v := by
  classical
  obtain ⟨i,_,mi⟩ := Finset.exists_min_image Finset.univ (fun i => u i/v i) Finset.univ_nonempty
  let c := u i/v i
  let w := u-c • v
  have wn (j : S) : 0≤w j := by
    change 0≤u j-c*v j
    exact sub_nonneg.mpr ((le_div_iff₀ (vp j)).mp (mi j (Finset.mem_univ _)))
  have we : A *ᵥ w=q • w := by
    simp only [w,Matrix.mulVec_sub,Matrix.mulVec_smul,uh,vh,smul_sub,smul_comm c q]
  have wz : w i=0 := by
    change u i-(u i/v i)*v i=0
    rw [div_mul_cancel₀ _ (vp i).ne',sub_self]
  refine ⟨c,sub_eq_zero.mp (show w=0 from ?_)⟩
  by_contra h
  exact (positive A hp hq we wn h i).ne' wz

omit [DecidableEq S] in
/-- A pointwise positive supersolution bounds the modulus of every
complex eigenvalue of a nonnegative matrix. -/
theorem eigen_bound (A : Matrix S S ℝ) (an : ∀ i j,0≤A i j) {q : ℝ} {v : S → ℝ}
    (vp : ∀ i,0<v i) (sup : ∀ i,(A *ᵥ v) i≤q*v i) (value : ℂ) (u : S → ℂ)
    (hu : u≠0) (eq : (A.map Complex.ofReal) *ᵥ u=value • u) : ‖value‖≤q := by
  classical
  obtain ⟨j,hj⟩ : ∃ j,u j≠0 := by contrapose! hu; exact funext hu
  obtain ⟨i,_,mx⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖/v i) ⟨j,Finset.mem_univ _⟩
  let c := ‖u i‖/v i
  have cp : 0<c := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj) (vp j)) (mx j (Finset.mem_univ _))
  have prod : c*v i=‖u i‖ := div_mul_cancel₀ _ (vp i).ne'
  have ei := congrFun eq i
  change (∑ t,(A i t:ℂ)*u t)=value*u i at ei
  have H : ‖value‖*‖u i‖≤q*‖u i‖ := calc
    _ = ‖∑ t,(A i t:ℂ)*u t‖ := by rw [ei,norm_mul]
    _ ≤ ∑ t,‖(A i t:ℂ)*u t‖ := norm_sum_le _ _
    _ ≤ ∑ t,A i t*(c*v t) := Finset.sum_le_sum fun t _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (an i t)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (vp t)).mp (mx t (Finset.mem_univ _))) (an i t)
    _ = c*(A *ᵥ v) i := by
      change _=c*∑ t,A i t*v t
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ c*(q*v i) := mul_le_mul_of_nonneg_left (sup i) cp.le
    _ = _ := by rw [←prod]; ring
  exact le_of_mul_le_mul_right H (prod ▸ mul_pos cp (vp i))

omit [DecidableEq S] in
/-- If the coordinates on the crystalline rows are nonnegative, a negative
minimum on the other rows contradicts the bound on their row sums. -/
theorem from_crystal (A : Matrix S S ℝ) (an : ∀ i j,0≤A i j) {q : ℝ}
    {C : S → Prop} (small : ∀ i,¬C i → (∑ j,A i j)<q) {v : S → ℝ}
    (ev : A *ᵥ v=q • v) (hc : ∀ i,C i → 0≤v i) : ∀ i,0≤v i := by
  classical
  by_contra! h
  obtain ⟨t,ht⟩ := h
  obtain ⟨i,_,mi⟩ := Finset.exists_min_image Finset.univ v ⟨t,Finset.mem_univ _⟩
  have vi : v i<0 := (mi t (Finset.mem_univ _)).trans_lt ht
  have ni : ¬C i := fun hi => vi.not_ge (hc i hi)
  have e := congrFun ev i
  change (∑ j,A i j*v j)=q*v i at e
  have lower : (∑ j,A i j)*v i≤q*v i := by
    rw [←e,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mi j (Finset.mem_univ _)) (an i j)
  exact (mul_lt_mul_of_neg_right (small i ni) vi).not_ge lower

end Baxter.XYZ.Honeycomb.Perron

