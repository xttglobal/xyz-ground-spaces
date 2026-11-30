/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheAuxiliary

/-! Equality of the wanted first-level contraction with the
two-colour row read in reverse site order. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

private theorem tensorWord_sum {I : Type*} [Fintype I] (s : K) (n : ℕ) (vs : List K) (F : I → List (Fin 2) → K) :
    tensorWord s n vs (fun cs => ∑ i,F i cs)=∑ i,tensorWord s n vs (F i) := by
  classical
  generalize (Finset.univ : Finset I)=S
  induction S using Finset.induction_on with
  | empty => simp [tensorWord,overColours_zero]
  | insert a S h ih => simp only [Finset.sum_insert h,tensorWord_add,ih]

def collectD (s : K) (n : ℕ) (u : K) (a b : Fin 2) (vs : List K) (F : List (Fin 2) → K) : Wave K :=
  overColours vs (fun xs => F (colourWord xs) • wantedD s n u a b xs)

private theorem collectD_cons (s : K) (n : ℕ) (u v : K) (a b : Fin 2) (vs : List K) (F : List (Fin 2) → K) :
    collectD s n u a b (v::vs) F=(distinctWeight s (u/v))⁻¹ •
      ((∑ c : Fin 2,straight s (u/v) b.succ c.succ • create s v c (collectD s n u a b vs (fun ds => F (c::ds))))+
       ∑ c : Fin 2,exchange s (u/v) c.succ b.succ • create s v b (collectD s n u a c vs (fun ds => F (c::ds)))) := by
  rw [←Finset.sum_add_distrib,Finset.smul_sum]
  change (∑ c : Fin 2,overColours vs (fun xs => F (c::colourWord xs) • wantedD s n u a b ((v,c)::xs)))=_
  apply Finset.sum_congr rfl
  intro c _
  let op : Module.End K (Wave K) := create s v c
  let op' : Module.End K (Wave K) := create s v b
  let d := (distinctWeight s (u/v))⁻¹
  let l := straight s (u/v) b.succ c.succ
  let r := exchange s (u/v) c.succ b.succ
  change overColours vs (fun xs => F (c::colourWord xs) • (d • (l • op (wantedD s n u a b xs)+r • op' (wantedD s n u a c xs))))=_
  change _=d • (l • op.toAddMonoidHom (overColours vs _)+r • op'.toAddMonoidHom (overColours vs _))
  rw [overColours_linear op.toAddMonoidHom,overColours_linear op'.toAddMonoidHom,
    ←overColours_smul,←overColours_smul,←overColours_add,←overColours_smul]
  congr 1
  funext xs
  change _=d • (l • op (F (c::colourWord xs) • wantedD s n u a b xs)+
    r • op' (F (c::colourWord xs) • wantedD s n u a c xs))
  rw [map_smul,map_smul]
  module

theorem wanted_auxiliary (s : K) (n : ℕ) (u : K) (a b : Fin 2) (vs : List K) (F : List (Fin 2) → K) :
    collectD s n u a b vs F=tensorWord s n vs (auxEntry s u a b vs F) := by
  classical
  induction vs generalizing b F with
  | nil => by_cases h : a=b <;> simp [collectD,tensorWord,overColours,wantedD,creationWord,auxEntry,colourWord,h]
  | cons v vs ih =>
    rw [collectD_cons,tensorWord_cons]
    simp_rw [ih]
    let d := (distinctWeight s (u/v))⁻¹
    let W (b c : Fin 2) := tensorWord s n vs (auxEntry s u a b vs (fun ds => F (c::ds)))
    let L (c : Fin 2) := straight s (u/v) b.succ c.succ
    let R (c : Fin 2) := exchange s (u/v) c.succ b.succ
    have step (c : Fin 2) : tensorWord s n vs (fun cs => auxEntry s u a b (v::vs) F (c::cs))=
        d • (L c • W b c+(if c=b then ∑ j,R j • W j j else 0)) := by
      by_cases hc : c=b
      · simp only [auxEntry,if_pos hc,tensorWord_smul,tensorWord_add,tensorWord_sum]
        rfl
      · simp only [auxEntry,if_neg hc,add_zero,tensorWord_smul]
        rfl
    simp_rw [step,map_smul,map_add,←Finset.smul_sum]
    congr 1
    rw [Finset.sum_add_distrib]
    congr 1
    · simp [L,W]
    · have hb : b=0 ∨ b=1 := by omega
      rcases hb with rfl|rfl <;> simp [Fin.sum_univ_two,R,W]

end Baxter.XYZ.Honeycomb.Bethe
