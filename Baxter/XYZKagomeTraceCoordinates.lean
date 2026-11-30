/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAmbientTraceBlock
import Baxter.XYZKagomeTraceScaling
import Baxter.XYZKagomeFilteredTrace

/-! Exterior coordinates on the mapping cone of physical duality.
Algebraic functionals split into all complementary exterior subsets
since there are finitely many physical rows. -/
noncomputable section
namespace Baxter.XYZ.Cech

theorem cone_exact_iff {A B : SquareZero} (f : Chain A B) :
    f.complete ↔ ∀ v : (SquareZero.cone f).V,(SquareZero.cone f).d v=0 → ∃ w,(SquareZero.cone f).d w=v := by
  constructor
  · rintro H ⟨y,x⟩ h
    have hx : -A.d x=0 := congrArg Prod.snd h
    have hy : B.d y+f.linear x=0 := congrArg Prod.fst h
    obtain ⟨a,b,ha,hb⟩ := H x (-y) (neg_eq_zero.mp hx) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_right hy)
    refine ⟨(-b,-a),Prod.ext ?_ ?_⟩
    · change B.d (-b)+f.linear (-a)=y
      rw [map_neg,map_neg,←neg_add_rev,hb,neg_neg]
    · change -A.d (-a)=x
      rw [map_neg,neg_neg,ha]
  · intro H x y hx hy
    have h : (SquareZero.cone f).d (-y,x)=0 := Prod.ext (by change B.d (-y)+f.linear x=0; rw [map_neg,hy,neg_add_cancel])
      (by change -A.d x=0; rw [hx,neg_zero])
    obtain ⟨⟨b,a⟩,he⟩ := H _ h
    have H₁ : B.d b+f.linear a= -y := congrArg Prod.fst he
    have H₂ : -A.d a=x := congrArg Prod.snd he
    refine ⟨-a,-b,(map_neg _ _).trans H₂,?_⟩
    rw [map_neg,map_neg,←neg_add_rev,H₁,neg_neg]

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

abbrev spinAt (s : Finset (Fin k)) := (laurentColumn (spinTwist e index s)).space

def subsetSingle (s : Finset (Fin k)) : spinAt e index s →ₗ[ℂ] TraceFamily e index :=
  LinearMap.single ℂ (fun t => spinAt e index t) s

def functionalSlot (l : Module.Dual ℂ (TraceFamily e index)) (s : Finset (Fin k)) : Module.Dual ℂ (spinAt e index sᶜ) :=
  l.comp (subsetSingle e index sᶜ)

def joinSlots (a : (s : Finset (Fin k)) → Module.Dual ℂ (spinAt e index sᶜ)) : Module.Dual ℂ (TraceFamily e index) :=
  ∑ s,a s ∘ₗ LinearMap.proj sᶜ

theorem joinSlots_eval (a) (v : TraceFamily e index) : joinSlots e index a v=∑ s,a s (v sᶜ) := by
  simp [joinSlots,LinearMap.sum_apply]

theorem joinSlots_right (l : Module.Dual ℂ (TraceFamily e index)) :
    joinSlots e index (functionalSlot e index l)=l := by
  apply LinearMap.ext
  intro v
  rw [joinSlots_eval]
  change (∑ s,l (subsetSingle e index sᶜ (v sᶜ)))=l v
  rw [←map_sum]
  apply congrArg l
  rw [show (∑ s,subsetSingle e index sᶜ (v sᶜ))=∑ s,subsetSingle e index s (v s) from
    Equiv.sum_comp (compl_involutive.toPerm (compl : Finset (Fin k) → _)) (fun s => subsetSingle e index s (v s))]
  funext t
  simp [subsetSingle]

theorem joinSlots_left (a : (s : Finset (Fin k)) → Module.Dual ℂ (spinAt e index sᶜ)) (s) :
    functionalSlot e index (joinSlots e index a) s=a s := by
  apply LinearMap.ext
  intro v
  change joinSlots e index a (subsetSingle e index sᶜ v)=a s v
  rw [joinSlots_eval,Finset.sum_eq_single s]
  · simp [subsetSingle]
  · intro t _ h
    have ht : tᶜ ≠ sᶜ := (compl_injective.ne h)
    simp [subsetSingle,LinearMap.single_apply,Pi.single_eq_of_ne ht]
  · simp

def tracePiece (s : Finset (Fin k)) : Chain (laurentColumn (spinTwist e index s)).traceFold
    (scaleBlock (laurentColumn (spinTwist e index sᶜ)).fold.dual ((-1:ℂ)^sᶜ.card)) :=
  orientedColumn _ _ (complementary_spin_twist e index s) sᶜ.card (wedgeOrientation s)

private theorem wedgeOrientation_ne (s : Finset (Fin k)) : wedgeOrientation s≠0 := by
  unfold wedgeOrientation
  apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> apply pow_ne_zero <;> norm_num

theorem tracePiece_exact (s : Finset (Fin k)) : ∀ v : (SquareZero.cone (tracePiece e index s)).V,
    (SquareZero.cone (tracePiece e index s)).d v=0 → ∃ w,(SquareZero.cone (tracePiece e index s)).d w=v :=
  (cone_exact_iff _).mp (orientedColumn_complete _ _ _ _ _ (wedgeOrientation_ne s))

def traceCoordinates : (SquareZero.cone (ambientDualChain e index z)).V ≃ₗ[ℂ]
    ((s : Finset (Fin k)) → (SquareZero.cone (tracePiece e index s)).V) where
  toFun a s := (functionalSlot e index a.1 s,a.2 s)
  invFun a := (joinSlots e index (fun s => (a s).1),fun s => (a s).2)
  left_inv a := Prod.ext (joinSlots_right e index a.1) rfl
  right_inv a := funext (fun s => Prod.ext (joinSlots_left e index (fun s => (a s).1) s) rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slot_ambientPair (v : TraceFamily e index) (s : Finset (Fin k)) :
    functionalSlot e index (ambientPair e index v) s=(tracePiece e index s).linear (v s) := by
  apply LinearMap.ext
  intro w
  change ambientPair e index v (subsetSingle e index sᶜ w)=_
  rw [ambientPair_eval]
  rw [physicalExteriorTrace,Finset.sum_eq_single s]
  · rw [show subsetSingle e index sᶜ w sᶜ=w from Pi.single_eq_same ..]
    rfl
  · intro t _ h
    have ht : tᶜ≠sᶜ := compl_injective.ne h
    rw [show subsetSingle e index sᶜ w tᶜ=0 from Pi.single_eq_of_ne ht _,map_zero,mul_zero]
  · simp

end Baxter.XYZ.Cech
