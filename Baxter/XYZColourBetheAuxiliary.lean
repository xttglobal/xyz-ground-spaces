/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheWanted

/-! The two-colour auxiliary transfer that appears in the wanted part of
the first-level diagonal action. The first listed spectral site is the
last horizontal site in this row contraction. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

def overColours {V : Type*} [AddCommMonoid V] : List K → (Rapidities K → V) → V
  | [],F => F []
  | u::vs,F => ∑ b : Fin 2,overColours vs (fun xs => F ((u,b)::xs))

def colourWord (xs : Rapidities K) := xs.map Prod.snd

def tensorWord (s : K) (n : ℕ) (vs : List K) (F : List (Fin 2) → K) : Wave K :=
  overColours vs (fun xs => F (colourWord xs) • creationWord s n xs)

omit [Field K] in
theorem overColours_congr {V : Type*} [AddCommMonoid V] (vs : List K) (F G : Rapidities K → V)
    (h : ∀ xs,xs.map Prod.fst=vs → F xs=G xs) : overColours vs F=overColours vs G := by
  induction vs generalizing F G with
  | nil => exact h [] rfl
  | cons v vs ih =>
    apply Finset.sum_congr rfl
    intro b _
    exact ih _ _ (fun xs hx => h ((v,b)::xs) (by simp [hx]))

omit [Field K] in
theorem overColours_linear {V W : Type*} [AddCommMonoid V] [AddCommMonoid W] (L : V →+ W)
    (vs : List K) (F : Rapidities K → V) : L (overColours vs F)=overColours vs (fun xs => L (F xs)) := by
  induction vs generalizing F with
  | nil => rfl
  | cons v vs ih => simp only [overColours,map_sum,ih]

omit [Field K] in
theorem overColours_add {V : Type*} [AddCommMonoid V]
    (vs : List K) (F G : Rapidities K → V) : overColours vs (fun xs => F xs+G xs)=overColours vs F+overColours vs G := by
  induction vs generalizing F G with
  | nil => rfl
  | cons v vs ih => simp only [overColours,ih,Finset.sum_add_distrib]

omit [Field K] in
theorem overColours_zero {V : Type*} [AddCommMonoid V] (vs : List K) :
    overColours vs (fun _ => (0:V))=0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [overColours,ih,Finset.sum_const_zero]

theorem overColours_smul {V : Type*} [AddCommGroup V] [Module K V]
    (c : K) (vs : List K) (F : Rapidities K → V) : overColours vs (fun xs => c • F xs)=c • overColours vs F :=
  (overColours_linear ((c • (LinearMap.id : Module.End K V)).toAddMonoidHom) vs F).symm

theorem tensorWord_cons (s : K) (n : ℕ) (v : K) (vs : List K) (F : List (Fin 2) → K) :
    tensorWord s n (v::vs) F=∑ c : Fin 2,create s v c (tensorWord s n vs (fun cs => F (c::cs))) := by
  simp only [tensorWord,overColours,colourWord,List.map_cons,creationWord]
  apply Finset.sum_congr rfl
  intro c _
  have h := overColours_linear (create s v c).toAddMonoidHom vs (fun xs => F (c::xs.map Prod.snd) • creationWord s n xs)
  change create s v c _=overColours vs (fun xs => create s v c (F (c::xs.map Prod.snd) • creationWord s n xs)) at h
  simpa only [map_smul] using h.symm

def auxEntry (s u : K) (a b : Fin 2) : List K → (List (Fin 2) → K) → List (Fin 2) → K
  | [],F,_ => if a=b then F [] else 0
  | _::_,_,[] => 0
  | v::vs,F,d::ds => (distinctWeight s (u/v))⁻¹*
    (straight s (u/v) b.succ d.succ * auxEntry s u a b vs (fun cs => F (d::cs)) ds +
     (if d=b then ∑ c : Fin 2,exchange s (u/v) c.succ b.succ * auxEntry s u a c vs (fun cs => F (c::cs)) ds else 0))

def auxTransfer (s u : K) (vs : List K) (F : List (Fin 2) → K) (ds : List (Fin 2)) :=
  ∑ a : Fin 2,auxEntry s u a a vs F ds

theorem tensorWord_add (s : K) (n : ℕ) (vs : List K) (F G : List (Fin 2) → K) :
    tensorWord s n vs (fun cs => F cs+G cs)=tensorWord s n vs F+tensorWord s n vs G := by
  simp only [tensorWord,add_smul,overColours_add]

theorem tensorWord_smul (s : K) (n : ℕ) (vs : List K) (k : K) (F : List (Fin 2) → K) :
    tensorWord s n vs (fun cs => k*F cs)=k • tensorWord s n vs F := by
  simp only [tensorWord,←smul_smul,overColours_smul]

end Baxter.XYZ.Honeycomb.Bethe
