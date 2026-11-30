/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeExteriorStokes
import Baxter.XYZKagomeCechColumnDual

/-! The physical ambient total complex and its full trace as a chain
map into the algebraic dual of the same physical complex. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

def traceVertical : TraceFamily e index →ₗ[ℂ] TraceFamily e index := LinearMap.pi (fun s =>
  (-1:ℂ)^s.card • (laurentColumn (spinTwist e index s)).D.comp (LinearMap.proj s))

def traceParity : TraceFamily e index →ₗ[ℂ] TraceFamily e index := LinearMap.pi (fun s =>
  (-1:ℂ)^s.card • (laurentColumn (spinTwist e index s)).sign.comp (LinearMap.proj s))

private theorem diagonal_anti (Q : ∀ s,(laurentColumn (spinTwist e index s)).space →ₗ[ℂ]
      (laurentColumn (spinTwist e index s)).space)
    (hQ : ∀ s i hi v,Q s ((physicalSubsetRows e index z).row s i hi v)=
      (physicalSubsetRows e index z).row s i hi (Q (insert i s) v)) (v : TraceFamily e index) :
    let K := physicalSubsetRows e index z
    let G (a : TraceFamily e index) (s : Finset (Fin k)) := (-1:ℂ)^s.card • Q s (a s)
    G (K.boundary v) = -(K.boundary (G v)) := by
  funext s
  dsimp only
  rw [Pi.neg_apply,SubsetRows.boundary_apply,SubsetRows.boundary_apply,map_sum,Finset.smul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈s
  · simp [SubsetRows.summand,hi]
  · simp only [SubsetRows.summand,dif_neg hi,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_smul,
      Finset.card_insert_of_notMem hi,pow_succ,mul_neg_one,neg_smul,map_neg,smul_neg,neg_neg]
    rw [hQ s i hi]
    exact smul_comm _ _ _

private theorem sign_square (m : ℕ) : (-1:ℂ)^m*(-1:ℂ)^m=1 := by rw [←mul_pow]; norm_num

def ambientBlock : DifferentialBlock where
  space := ModuleCat.of ℂ (TraceFamily e index)
  D := traceVertical e index+(physicalSubsetRows e index z).boundary
  sign := traceParity e index
  square v := by
    let K := physicalSubsetRows e index z
    let V := traceVertical e index
    have antic : V (K.boundary v) = -K.boundary (V v) :=
      diagonal_anti e index z (fun s => (laurentColumn (spinTwist e index s)).D)
        (fun s i h a => rowBetween_chain e z _ _ _ _ (spinTwist_insert e index s i h) a) v
    have vv : V (V v)=0 := by
      funext s
      change (-1:ℂ)^s.card • (laurentColumn _).D ((-1:ℂ)^s.card • (laurentColumn _).D _)=0
      rw [map_smul,(laurentColumn (spinTwist e index s)).square,smul_zero,smul_zero]
    change V (V v+K.boundary v)+K.boundary (V v+K.boundary v)=0
    rw [map_add,map_add,vv,K.boundary_square,antic]; abel
  invol v := by
    funext s
    let C := laurentColumn (spinTwist e index s)
    change (-1:ℂ)^s.card • C.sign ((-1:ℂ)^s.card • C.sign (v s))=_
    rw [map_smul,smul_smul,sign_square,C.invol,one_smul]
  anti v := by
    let K := physicalSubsetRows e index z
    let V := traceVertical e index
    let P := traceParity e index
    have antic : P (K.boundary v) = -K.boundary (P v) :=
      diagonal_anti e index z (fun s => (laurentColumn (spinTwist e index s)).sign)
        (fun s i h a => rowBetween_sign e z _ _ _ _ (spinTwist_insert e index s i h) a) v
    have pv : P (V v)= -V (P v) := by
      funext s
      let C := laurentColumn (spinTwist e index s)
      change (-1:ℂ)^s.card • C.sign ((-1:ℂ)^s.card • C.D (v s))= -((-1:ℂ)^s.card • C.D ((-1:ℂ)^s.card • C.sign (v s)))
      rw [map_smul,map_smul,C.anti,smul_neg,smul_neg]
    change P (V v+K.boundary v)= -(V (P v)+K.boundary (P v))
    rw [map_add,pv,antic]; abel

def ambientPair : TraceFamily e index →ₗ[ℂ] Module.Dual ℂ (TraceFamily e index) :=
  ∑ s : Finset (Fin k),wedgeOrientation s •
    (LinearMap.dualMap (LinearMap.proj sᶜ : TraceFamily e index →ₗ[ℂ] _)).comp
      ((spinColumnPair _ _ (complementary_spin_twist e index s)).comp
        (((laurentColumn (spinTwist e index s)).sign^sᶜ.card).comp (LinearMap.proj s)))

theorem ambientPair_eval (v w : TraceFamily e index) :
    ambientPair e index v w=physicalExteriorTrace e index v w := by
  simp only [ambientPair,physicalExteriorTrace,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.dualMap_apply,LinearMap.proj_apply,smul_eq_mul]

def ambientDualChain : Chain (ambientBlock e index z).traceFold (ambientBlock e index z).fold.dual where
  linear := ambientPair e index
  commutes x := by
    apply LinearMap.ext
    intro w
    let C := ambientBlock e index z
    change ambientPair e index x (C.D w)=ambientPair e index (C.sign (C.D x)) w
    rw [C.anti]
    have neg := LinearMap.congr_fun ((ambientPair e index).map_neg (C.D (C.sign x))) w
    change ambientPair e index (-(C.D (C.sign x))) w= -(ambientPair e index (C.D (C.sign x)) w) at neg
    rw [neg]
    have st := physical_exterior_stokes e index z (C.sign x) w
    change physicalExteriorTrace e index (C.D (C.sign x)) w+physicalExteriorTrace e index (C.sign (C.sign x)) (C.D w)=0 at st
    rw [←ambientPair_eval,←ambientPair_eval] at st
    rw [C.invol] at st
    exact eq_neg_of_add_eq_zero_right st

end Baxter.XYZ.Cech
