/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeTraceCoordinates
import Baxter.XYZCechSubsetRemoval

/-! Perfectness of the wedge trace on the full physical product-cover
Čech--Koszul complex. Higher exterior slots disappear successively in
the mapping cone, leaving the perfect Laurent residues on its diagonal. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool) (z : ℂ)

private theorem boundary_below (v : TraceFamily e index) (s : Finset (Fin k))
    (h : ∀ t,s.card<t.card → v t=0) : (physicalSubsetRows e index z).boundary v s=0 := by
  rw [SubsetRows.boundary_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈s
  · simp [SubsetRows.summand,hi]
  · simp [SubsetRows.summand,hi,h _ (by rw [Finset.card_insert_of_notMem hi]; omega)]

private theorem vertical_single (s : Finset (Fin k)) (v : spinAt e index s) :
    traceVertical e index (subsetSingle e index s v)=subsetSingle e index s
      ((-1:ℂ)^s.card • (laurentColumn (spinTwist e index s)).D v) := by
  funext t
  by_cases ht : t=s
  · subst t; simp [traceVertical,subsetSingle]
  · simp [traceVertical,subsetSingle,Pi.single_eq_of_ne ht]

private theorem transpose_boundary_below (l : Module.Dual ℂ (TraceFamily e index)) (s : Finset (Fin k))
    (h : ∀ t,s.card<t.card → functionalSlot e index l t=0) (v : spinAt e index sᶜ) :
    l ((physicalSubsetRows e index z).boundary (subsetSingle e index sᶜ v))=0 := by
  let K := physicalSubsetRows e index z
  conv_lhs => rw [←joinSlots_right e index l]
  rw [joinSlots_eval]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : s.card<t.card
  · rw [h t ht]; rfl
  · have eb : K.boundary (subsetSingle e index sᶜ v) tᶜ=0 := by
      apply K.boundary_single_other
      intro i hi H
      have eq := congrArg Finset.card H
      rw [Finset.card_insert_of_notMem hi] at eq
      have x := Finset.card_compl_add_card s
      have y := Finset.card_compl_add_card t
      omega
    rw [eb,map_zero]

private theorem physical_diagonal (a : (SquareZero.cone (ambientDualChain e index z)).V) (s : Finset (Fin k))
    (h : ∀ t,s.card<t.card → traceCoordinates e index z a t=0) :
    traceCoordinates e index z ((SquareZero.cone (ambientDualChain e index z)).d a) s=
      (SquareZero.cone (tracePiece e index s)).d (traceCoordinates e index z a s) := by
  let K := physicalSubsetRows e index z
  let C := laurentColumn (spinTwist e index s)
  let E := laurentColumn (spinTwist e index sᶜ)
  have hu : ∀ t,s.card<t.card → a.2 t=0 := fun t ht => congrArg Prod.snd (h t ht)
  have hl : ∀ t,s.card<t.card → functionalSlot e index a.1 t=0 := fun t ht => congrArg Prod.fst (h t ht)
  apply Prod.ext
  · apply LinearMap.ext
    intro w
    let u := subsetSingle e index sᶜ w
    change a.1 ((traceVertical e index) u+K.boundary u)+ambientPair e index a.2 u =
      (-1:ℂ)^sᶜ.card * functionalSlot e index a.1 s (E.D w)+(tracePiece e index s).linear (a.2 s) w
    have L := transpose_boundary_below e index z a.1 s hl w
    have ea := LinearMap.congr_fun (slot_ambientPair e index a.2 s) w
    change ambientPair e index a.2 u=_ at ea
    dsimp only [u] at *
    let l : Module.Dual ℂ (TraceFamily e index) := a.1
    change l (_+_)+_= _
    rw [l.map_add,L,add_zero,vertical_single,ea]
    have H := LinearMap.map_smul (functionalSlot e index a.1 s) ((-1:ℂ)^sᶜ.card) (E.D w)
    change _+_=_
    exact congrArg (·+_) H
  · have H := boundary_below e index z a.2 s hu
    change -((-1:ℂ)^s.card • C.sign ((-1:ℂ)^s.card • C.D (a.2 s)+K.boundary a.2 s)) = -C.sign (C.D (a.2 s))
    rw [H,add_zero,map_smul,smul_smul,←mul_pow]
    norm_num

theorem ambientDualChain_complete : (ambientDualChain e index z).complete := by
  let f := ambientDualChain e index z
  let K := SquareZero.cone f
  let P := fun s => SquareZero.cone (tracePiece e index s)
  let E := traceCoordinates e index z
  let D := E.toLinearMap.comp (K.d.comp E.symm.toLinearMap)
  apply (cone_exact_iff f).mpr
  intro a ha
  have closed : D (E a)=0 := by
    change E (K.d (E.symm (E a)))=0
    rw [E.symm_apply_apply,ha,map_zero]
  have square (v) : D (D v)=0 := by change E (K.d (E.symm (E (K.d (E.symm v)))))=0; rw [E.symm_apply_apply,K.square,map_zero]
  have diag (v) (s) (h : ∀ t,s.card<t.card → v t=0) : D v s=(P s).d (v s) := by
    have H := physical_diagonal e index z (E.symm v) s (fun t ht => by change E (E.symm v) t=0; rw [E.apply_symm_apply,h t ht])
    change E (K.d (E.symm v)) s=(P s).d (E (E.symm v) s) at H
    rwa [E.apply_symm_apply] at H
  obtain ⟨v,hv⟩ := triangular_exact P D square (tracePiece_exact e index) diag (E a) closed
  exact ⟨E.symm v,E.injective hv⟩

end Baxter.XYZ.Cech
