/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNestedTrain

/-! The inhomogeneous two-colour RTT operators for the nested chain. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

private theorem thin_add (s t : K) (a : Fin 2) (cs : TaggedWord K) (F G : Fin 2 → TaggedWord K → K) :
    thinSweep s t a cs (fun i w => F i w+G i w)=thinSweep s t a cs F+thinSweep s t a cs G := by
  simpa only [one_mul] using thin_linear s t 1 1 a cs F G

theorem thin_zero (s t : K) (a : Fin 2) (cs : TaggedWord K) :
    thinSweep s t a cs (fun _ _ => 0)=0 := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => obtain ⟨z,c⟩ := c; simp [thinSweep,thinVertex,ih]

theorem thin_mul (s t r : K) (a : Fin 2) (cs : TaggedWord K) (F : Fin 2 → TaggedWord K → K) :
    thinSweep s t a cs (fun i w => r*F i w)=r*thinSweep s t a cs F := by
  simpa only [zero_mul,add_zero] using thin_linear s t r 0 a cs F F

def thinEntry (s t : K) (a b : Fin 2) : Module.End K (ThinWave K) where
  toFun f cs := thinSweep s t a cs (fun j w => if j=b then f w else 0)
  map_add' f g := by
    funext cs
    simpa only [Pi.add_apply,←ite_add_zero] using thin_add s t a cs
      (fun j w => if j=b then f w else 0) (fun j w => if j=b then g w else 0)
  map_smul' r f := by
    funext cs
    simpa only [Pi.smul_apply,smul_eq_mul,mul_ite,mul_zero,RingHom.id_apply] using
      thin_mul s t r a cs (fun j w => if j=b then f w else 0)

private theorem two_nested_entry (s u v : K) (a b k l : Fin 2) (cs : TaggedWord K) (f : ThinWave K) :
    thinSweep s u a cs (fun i ws => thinSweep s v b ws (fun j ds => if i=k ∧ j=l then f ds else 0))=
      (thinEntry s u a k * thinEntry s v b l) f cs := by
  change _=thinSweep s u a cs (fun i ws => if i=k then thinSweep s v b ws _ else 0)
  congr 1
  funext i ws
  by_cases hi : i=k <;> simp [hi,thin_zero]

/-- Component form of RTT, with noncommuting operators and
explicit wanted and exchanged terms. -/
theorem thin_RTT (s u v : K) (a b k l : Fin 2) :
    straight s u a.succ b.succ • (thinEntry s (u*v) a k * thinEntry s v b l)+
      exchange s u a.succ b.succ • (thinEntry s (u*v) b k * thinEntry s v a l)=
    straight s u k.succ l.succ • (thinEntry s v b l * thinEntry s (u*v) a k)+
      exchange s u l.succ k.succ • (thinEntry s v b k * thinEntry s (u*v) a l) := by
  ext f cs
  let F (i j : Fin 2) (ds : TaggedWord K) := if i=k ∧ j=l then f ds else 0
  have H := thin_train s u v a b cs F
  change thinVertex _ _ _ _ (fun p q => thinSweep s (u*v) p cs (fun P ws =>
    thinSweep s v q ws (fun Q ds => if P=k ∧ Q=l then f ds else 0)))=_ at H
  simp_rw [two_nested_entry] at H
  have localR (p q : Fin 2) (ds : TaggedWord K) :
      thinVertex s u p q (fun i j => F i j ds)=
        straight s u k.succ l.succ*(if q=l ∧ p=k then f ds else 0)+exchange s u l.succ k.succ*(if q=k ∧ p=l then f ds else 0) := by
    unfold thinVertex F
    dsimp only
    congr 1
    · by_cases h : p=k ∧ q=l
      · obtain ⟨rfl,rfl⟩ := h; simp
      · have ne : ¬(q=l ∧ p=k) := fun t => h ⟨t.2,t.1⟩
        rw [if_neg h,if_neg ne,mul_zero,mul_zero]
    · by_cases h : q=k ∧ p=l
      · obtain ⟨rfl,rfl⟩ := h; simp
      · rw [if_neg h,mul_zero,mul_zero]
  simp_rw [localR,thin_linear] at H
  rw [two_nested_entry,two_nested_entry] at H
  exact H

end Baxter.XYZ.Honeycomb.Bethe
