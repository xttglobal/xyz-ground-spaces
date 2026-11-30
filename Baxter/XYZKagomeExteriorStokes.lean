/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeSubsetResidue
import Baxter.XYZKagomeCechRowSign

/-! Stokes' formula for the wedge trace of the simultaneous physical
spin-product and signed-subset differentials. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {k n x y : ℕ} (e : Fin n ≃ Edge x y)
variable (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

abbrev TraceFamily := (s : Finset (Fin k)) → (laurentColumn (spinTwist e index s)).space

def totalParity (v : TraceFamily e index) (s : Finset (Fin k)) :=
  (-1:ℂ)^s.card • (laurentColumn (spinTwist e index s)).sign (v s)

def totalVertical (v : TraceFamily e index) (s : Finset (Fin k)) :=
  (-1:ℂ)^s.card • (laurentColumn (spinTwist e index s)).D (v s)

private theorem signIterate_d (C : DifferentialBlock) (m : ℕ) (v : C.space) :
    (C.sign^m) (C.D v)=(-1:ℂ)^m • C.D ((C.sign^m) v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ' (-1:ℂ),Module.End.mul_apply,ih,map_smul,C.anti,mul_smul,neg_one_smul]
    simp

private theorem signIterate_sign (C : DifferentialBlock) (m : ℕ) (v : C.space) :
    (C.sign^m) (C.sign v)=C.sign ((C.sign^m) v) := by
  change (C.sign^m*C.sign) v=(C.sign*C.sign^m) v
  rw [←pow_succ,←pow_succ']

theorem physical_trace_vertical (v w : TraceFamily e index) :
    physicalExteriorTrace e index (totalVertical e index v) w+
      physicalExteriorTrace e index (totalParity e index v) (totalVertical e index w)=0 := by
  unfold physicalExteriorTrace
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro s _
  let C := laurentColumn (spinTwist e index s)
  let P := spinColumnPair _ _ (complementary_spin_twist e index s)
  change wedgeOrientation s*P ((C.sign^sᶜ.card) ((-1:ℂ)^s.card • C.D (v s))) (w sᶜ)+
    wedgeOrientation s*P ((C.sign^sᶜ.card) ((-1:ℂ)^s.card • C.sign (v s)))
      ((-1:ℂ)^sᶜ.card • (laurentColumn (spinTwist e index sᶜ)).D (w sᶜ))=0
  have st := spinColumnPair_stokes _ _ (complementary_spin_twist e index s) ((C.sign^sᶜ.card) (v s)) (w sᶜ)
  change P (C.D _) _+P (C.sign _) _=0 at st
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,signIterate_d,signIterate_sign]
  linear_combination wedgeOrientation s*(-1:ℂ)^s.card*(-1:ℂ)^sᶜ.card*st

private theorem sum_deletion_pairs {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Finset ι → ι → ℂ) (ha : ∀ s i,i∈s → A s i=0) (hb : ∀ s i,i∉s → B s i=0)
    (pair : ∀ s i,i∉s → A s i+B (insert i s) i=0) : (∑ s,∑ i,A s i)+(∑ s,∑ i,B s i)=0 := by
  rw [Finset.sum_comm,Finset.sum_comm (f:=B),←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  let flip (s : Finset ι) := if i∈s then s.erase i else insert i s
  have inv : Function.Involutive flip := by
    intro s
    by_cases h : i∈s <;> simp [flip,h]
  let F := inv.toPerm flip
  have eq : (∑ s,B (flip s) i)=∑ s,B s i := Equiv.sum_comp F (fun s => B s i)
  rw [←eq,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro s _
  by_cases h : i∈s
  · rw [ha s i h,zero_add,show flip s=s.erase i from if_pos h]
    exact hb _ _ (by simp)
  · simpa [flip,h] using pair s i h

private theorem trace_row_transport {α : Type*} (d : α → LaurentIndex n) (w : ∀ a,(laurentColumn (d a)).space)
    (v : Cell x y × Bool) (p : Bool) (D D' E : LaurentIndex n) (a b : α) (hab : a=b)
    (h : D'=addPowers D (rowWidth e v)) (h' : d a=negativeTwist D')
    (hE : E=negativeTwist D) (hrow : E=addPowers (d b) (rowWidth e v)) (u : (laurentColumn D).space) :
    spinColumnPair D' (d a) h' (rowBetween e z v p D D' h u) (w a)=
      spinColumnPair D E hE u (rowBetween e z v p (d b) E hrow (w b)) := by
  subst b
  exact spinColumnPair_row e z v p D D' _ E h h' hE hrow u (w a)

private theorem complement_delete (s : Finset (Fin k)) (i : Fin k) (hi : i∉s) :
    insert i (insert i s)ᶜ=sᶜ := by ext j; by_cases h : j=i <;> simp [h,hi]

private theorem traceRow (s : Finset (Fin k)) (i : Fin k) (hi : i∉s) (u w : TraceFamily e index) :
    let K := physicalSubsetRows e index z
    let t := insert i s
    let a := (laurentColumn (spinTwist e index t)).sign^sᶜ.card
    spinColumnPair _ _ (complementary_spin_twist e index s) (K.row s i hi (a (u t))) (w sᶜ)=
      spinColumnPair _ _ (complementary_spin_twist e index t) (a (u t))
        (K.row tᶜ i (by simp [t]) (w (insert i tᶜ))) :=
  trace_row_transport e z (spinTwist e index) w _ _ _ _ _ _ _ (complement_delete s i hi).symm
    (spinTwist_insert e index s i hi) (complementary_spin_twist e index _) (complementary_spin_twist e index _)
      (spinTwist_insert e index _ i (by simp)) _

theorem physical_trace_horizontal (v w : TraceFamily e index) :
    physicalExteriorTrace e index ((physicalSubsetRows e index z).boundary v) w+
      physicalExteriorTrace e index (totalParity e index v) ((physicalSubsetRows e index z).boundary w)=0 := by
  let K := physicalSubsetRows e index z
  let C (s : Finset (Fin k)) := laurentColumn (spinTwist e index s)
  let P (s : Finset (Fin k)) := spinColumnPair _ _ (complementary_spin_twist e index s)
  let A (s : Finset (Fin k)) (i : Fin k) :=
    wedgeOrientation s*P s (((C s).sign^sᶜ.card) (K.summand s i v)) (w sᶜ)
  let B (s : Finset (Fin k)) (i : Fin k) :=
    wedgeOrientation s*P s (((C s).sign^sᶜ.card) (totalParity e index v s)) (K.summand sᶜ i w)
  have L : physicalExteriorTrace e index (K.boundary v) w=∑ s,∑ i,A s i := by
    unfold physicalExteriorTrace
    apply Finset.sum_congr rfl
    intro s _
    rw [K.boundary_apply,map_sum,map_sum,LinearMap.sum_apply,Finset.mul_sum]
  have R : physicalExteriorTrace e index (totalParity e index v) (K.boundary w)=∑ s,∑ i,B s i := by
    unfold physicalExteriorTrace
    apply Finset.sum_congr rfl
    intro s _
    rw [K.boundary_apply,map_sum,Finset.mul_sum]
  rw [L,R]
  apply sum_deletion_pairs A B
  · intro s i hi
    simp [A,SubsetRows.summand,hi]
  · intro s i hi
    simp [B,SubsetRows.summand,hi]
  · intro s i hi
    let t := insert i s
    have ht : i∉tᶜ := by simp [t]
    have card : tᶜ.card+1=sᶜ.card := by
      rw [←Finset.card_insert_of_notMem ht,complement_delete s i hi]
    have parity : ((C t).sign^tᶜ.card) ((C t).sign (v t))=((C t).sign^sᶜ.card) (v t) := by
      rw [←card,pow_succ]; rfl
    have adj := traceRow e index z s i hi v w
    let X := P t (((C t).sign^sᶜ.card) (v t)) (K.row tᶜ i ht (w (insert i tᶜ)))
    have hA : A s i=wedgeOrientation s*insertionSign s i*X := by
      change wedgeOrientation s*P s (((C s).sign^sᶜ.card) (K.summand s i v)) (w sᶜ)=_
      simp only [SubsetRows.summand,dif_neg hi,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
        map_smul,smul_eq_mul]
      have hrow : ((C s).sign^sᶜ.card) (K.row s i hi (v t))=
          K.row s i hi (((C t).sign^sᶜ.card) (v t)) :=
        rowBetween_sign_pow e z _ _ _ _ (spinTwist_insert e index s i hi) _ _
      rw [hrow,show P s (K.row s i hi (((C t).sign^sᶜ.card) (v t))) (w sᶜ)=X from adj]
      ring
    have hB : B t i=(-1:ℂ)^(s.card+1)*wedgeOrientation t*insertionSign tᶜ i*X := by
      change wedgeOrientation t*P t (((C t).sign^tᶜ.card) ((-1:ℂ)^t.card • (C t).sign (v t))) (K.summand tᶜ i w)=_
      simp only [SubsetRows.summand,dif_neg ht,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
        map_smul,smul_eq_mul,parity]
      rw [show t.card=s.card+1 from Finset.card_insert_of_notMem hi]
      change _*(_*(_*X))=_
      ring
    rw [hA,hB,←add_mul,wedgeOrientation_delete s i hi,zero_mul]

def totalAmbientD (v : TraceFamily e index) : TraceFamily e index :=
  totalVertical e index v+(physicalSubsetRows e index z).boundary v

/-- The full trace kills the alternating total differential in the two
input slots, with the Koszul sign from the full spin-product complex. -/
theorem physical_exterior_stokes (v w : TraceFamily e index) :
    physicalExteriorTrace e index (totalAmbientD e index z v) w+
      physicalExteriorTrace e index (totalParity e index v) (totalAmbientD e index z w)=0 := by
  have left (a b t : TraceFamily e index) : physicalExteriorTrace e index (a+b) t=
      physicalExteriorTrace e index a t+physicalExteriorTrace e index b t := by
    simp [physicalExteriorTrace,map_add,mul_add,Finset.sum_add_distrib]
  have right (a b t : TraceFamily e index) : physicalExteriorTrace e index t (a+b)=
      physicalExteriorTrace e index t a+physicalExteriorTrace e index t b := by
    simp [physicalExteriorTrace,map_add,mul_add,Finset.sum_add_distrib]
  rw [totalAmbientD,totalAmbientD,left,right]
  linear_combination physical_trace_vertical e index v w+physical_trace_horizontal e index z v w

end Baxter.XYZ.Cech
