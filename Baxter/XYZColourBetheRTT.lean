/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheTrain

/-! Physical monodromy operators with fixed auxiliary endpoints. Their
commutation relations hold on functions of all finite colour words. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {A : Type*} [CommRing A]
abbrev Wave (A : Type*) := List (Fin 3) → A

private theorem sweep_add (s t : A) (a : Fin 3) (cs : List (Fin 3)) (F G : Fin 3 → List (Fin 3) → A) :
    sweep s t a cs (fun i w => F i w+G i w)=sweep s t a cs F+sweep s t a cs G := by
  simpa only [one_mul] using sweep_linear s t 1 1 a cs F G

theorem sweep_zero (s t : A) (a : Fin 3) (cs : List (Fin 3)) :
    sweep s t a cs (fun _ _ => 0)=0 := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => simp [sweep,applyVertex,ih]

theorem sweep_mul (s t r : A) (a : Fin 3) (cs : List (Fin 3)) (F : Fin 3 → List (Fin 3) → A) :
    sweep s t a cs (fun i w => r*F i w)=r*sweep s t a cs F := by
  simpa only [zero_mul,add_zero] using sweep_linear s t r 0 a cs F F

def entry (s t : A) (a b : Fin 3) : Module.End A (Wave A) where
  toFun f cs := sweep s t a cs (fun j w => if j=b then f w else 0)
  map_add' f g := by
    funext cs
    simpa only [Pi.add_apply,←ite_add_zero] using sweep_add s t a cs
      (fun j w => if j=b then f w else 0) (fun j w => if j=b then g w else 0)
  map_smul' r f := by
    funext cs
    simpa only [Pi.smul_apply,smul_eq_mul,mul_ite,mul_zero,RingHom.id_apply] using
      sweep_mul s t r a cs (fun j w => if j=b then f w else 0)

private theorem nested_entry (s u v : A) (a b k l : Fin 3) (cs : List (Fin 3)) (f : Wave A) :
    sweep s u a cs (fun i ws => sweep s v b ws (fun j ds => if i=k ∧ j=l then f ds else 0))=
      (entry s u a k * entry s v b l) f cs := by
  change _=sweep s u a cs (fun i ws => if i=k then sweep s v b ws _ else 0)
  congr 1
  funext i ws
  by_cases hi : i=k <;> simp [hi,sweep_zero]

/-- Component form of RTT, with noncommuting operators and
explicit wanted and exchanged terms. -/
theorem entry_RTT (s u v : A) (a b k l : Fin 3) :
    straight s u a b • (entry s (u*v) a k * entry s v b l)+
      exchange s u a b • (entry s (u*v) b k * entry s v a l)=
    straight s u k l • (entry s v b l * entry s (u*v) a k)+
      exchange s u l k • (entry s v b k * entry s (u*v) a l) := by
  ext f cs
  let F (i j : Fin 3) (ds : List (Fin 3)) := if i=k ∧ j=l then f ds else 0
  have H := train s u v a b cs F
  change applyVertex _ _ _ _ (fun p q => sweep s (u*v) p cs (fun P ws =>
    sweep s v q ws (fun Q ds => if P=k ∧ Q=l then f ds else 0)))=_ at H
  simp_rw [nested_entry] at H
  have localR (p q : Fin 3) (ds : List (Fin 3)) :
      applyVertex s u p q (fun i j => F i j ds)=
        straight s u k l*(if q=l ∧ p=k then f ds else 0)+exchange s u l k*(if q=k ∧ p=l then f ds else 0) := by
    unfold applyVertex F
    dsimp only
    congr 1
    · by_cases h : p=k ∧ q=l
      · obtain ⟨rfl,rfl⟩ := h; simp
      · have ne : ¬(q=l ∧ p=k) := fun t => h ⟨t.2,t.1⟩
        rw [if_neg h,if_neg ne,mul_zero,mul_zero]
    · by_cases h : q=k ∧ p=l
      · obtain ⟨rfl,rfl⟩ := h; simp
      · rw [if_neg h,mul_zero,mul_zero]
  simp_rw [localR,sweep_linear] at H
  rw [nested_entry,nested_entry] at H
  exact H

end Baxter.XYZ.Honeycomb.Bethe
