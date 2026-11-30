/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheOrdering

/-! Exact effect of adding zero-colour sites before and after Bethe creation
operators. These specializations distinguish terminal rapidities. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

def inspect (left : Bool) (m : ℕ) : Module.End K (Wave K) :=
  LinearMap.funLeft K K (fun w => if left then List.replicate m 0++w else w++List.replicate m 0)

def spectatorWeight (left : Bool) (s t : K) : K :=
  if left then equalWeight s t else distinctWeight s t

theorem sweep_append (s t : K) (a : Fin 3) (cs ds : List (Fin 3)) (F : Fin 3 → List (Fin 3) → K) :
    sweep s t a (cs++ds) F=sweep s t a cs (fun q ws => sweep s t q ds (fun b zs => F b (ws++zs))) := by
  induction cs generalizing a F with
  | nil => rfl
  | cons c cs ih =>
    change applyVertex s t a c _=applyVertex s t a c _
    congr 1
    funext p j
    exact ih p (fun q ws => F q (j::ws))

private theorem create_head (s t : K) (j : Fin 2) (f : Wave K) (cs : List (Fin 3)) :
    create s t j f (0::cs)=equalWeight s t*create s t j (fun ws => f (0::ws)) cs := by
  simp [sweep,applyVertex,straight,exchange,equalWeight,create,entry]

private theorem create_tail (s t : K) (j : Fin 2) (f : Wave K) (cs : List (Fin 3)) :
    create s t j f (cs++[0])=distinctWeight s t*create s t j (fun ws => f (ws++[0])) cs := by
  change sweep s t 0 (cs++[0]) _=_
  rw [sweep_append]
  change _=distinctWeight s t*sweep s t 0 cs (fun p ws => if p=j.succ then f (ws++[0]) else 0)
  rw [←sweep_mul]
  congr 1
  funext p ws
  by_cases hp : p=j.succ
  · subst p; simp [sweep,applyVertex,straight,Fin.succ_ne_zero,(Fin.succ_ne_zero j).symm,distinctWeight]
  · simp [sweep,applyVertex,straight,hp,(Fin.succ_ne_zero j).symm]

theorem inspect_create (left : Bool) (m : ℕ) (s t : K) (j : Fin 2) (f : Wave K) :
    inspect left m (create s t j f)=spectatorWeight left s t^m • create s t j (inspect left m f) := by
  induction m generalizing f with
  | zero =>
    cases left <;> simp [inspect,spectatorWeight,LinearMap.funLeft] <;> rfl
  | succ m ih =>
    cases left with
    | false =>
      let g : Wave K := fun w => f (w++[0])
      have h := ih g
      funext w
      change create s t j f (w++List.replicate (m+1) 0)=_ * create s t j _ w
      rw [show w++List.replicate (m+1) 0=(w++List.replicate m 0)++[0] from by simp [List.replicate_succ',List.append_assoc],
        create_tail]
      change _*(inspect false m (create s t j g) w)=_
      rw [h]
      have e : inspect false m g=inspect false (m+1) f := by
        funext ds; simp [g,inspect,List.replicate_succ',List.append_assoc]
      rw [e]
      simp only [Pi.smul_apply,smul_eq_mul,spectatorWeight,if_false,Bool.false_eq_true,pow_succ]
      ring
    | true =>
      let g : Wave K := fun w => f (0::w)
      have h := ih g
      funext w
      change create s t j f (List.replicate (m+1) 0++w)=_ * create s t j _ w
      rw [List.replicate_succ,List.cons_append,create_head]
      change _*(inspect true m (create s t j g) w)=_
      rw [h]
      have e : inspect true m g=inspect true (m+1) f := by funext ds; rfl
      rw [e]
      simp only [Pi.smul_apply,smul_eq_mul,spectatorWeight,ite_true,pow_succ]
      ring

theorem inspect_seed (left : Bool) (m n : ℕ) : inspect (K:=K) left m (seed (n+m))=seed n := by
  have vac (c d : List (Fin 3)) : vacuum (A:=K) (c++d)=vacuum c*vacuum d := by
    induction c with
    | nil => simp [vacuum]
    | cons i c ih => by_cases h : i=0 <;> simp [vacuum,ih,h]
  have vr (k : ℕ) : vacuum (A:=K) (List.replicate k 0)=1 := by induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,vacuum,ih]
  funext w
  cases left <;> simp [inspect,seed,lengthPart,vac,vr,Nat.add_comm]

end Baxter.XYZ.Honeycomb.Bethe
