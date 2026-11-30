/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheRTT

/-! Inhomogeneous two-colour monodromy on the first-level rapidities.
Site rapidities remain attached to their colours throughout the chain. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

def thinVertex (s u : K) (a b : Fin 2) (F : Fin 2 → Fin 2 → K) : K :=
  straight s u a.succ b.succ*F a b+exchange s u a.succ b.succ*F b a

theorem thin_yang_baxter (s u v : K) (F : Fin 2 → Fin 2 → Fin 2 → K) (a b c : Fin 2) :
    thinVertex s u a b (fun i j => thinVertex s (u*v) i c (fun p r =>
      thinVertex s v j r (fun q t => F p q t)))=
    thinVertex s v b c (fun j l => thinVertex s (u*v) a l (fun p r =>
      thinVertex s u p j (fun h q => F h q r))) := by
  let f (i j k : Fin 3) : K := Fin.cases 0 (fun a => Fin.cases 0 (fun b => Fin.cases 0 (F a b) k) j) i
  simpa only [f,applyVertex,thinVertex,Fin.cases_succ] using yang_baxter s u v f a.succ b.succ c.succ

abbrev TaggedWord (K : Type*) := List (K × Fin 2)
abbrev ThinWave (K : Type*) := TaggedWord K → K

def thinSweep (s u : K) (a : Fin 2) : TaggedWord K → (Fin 2 → ThinWave K) → K
  | [],F => F a []
  | (v,c)::cs,F => thinVertex s (u/v) a c (fun p j =>
      thinSweep s u p cs (fun q w => F q ((v,j)::w)))

theorem thin_linear (s u l r : K) (a : Fin 2) (cs : TaggedWord K) (F G : Fin 2 → ThinWave K) :
    thinSweep s u a cs (fun q w => l*F q w+r*G q w)=l*thinSweep s u a cs F+r*thinSweep s u a cs G := by
  induction cs generalizing a F G with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨v,c⟩ := c
    simp only [thinSweep,thinVertex]
    rw [ih,ih]
    ring

private theorem thin_slide (s t u : K) (a : Fin 2) (cs : TaggedWord K) (b c : Fin 2)
    (H : Fin 2 → TaggedWord K → Fin 2 → Fin 2 → K) :
    thinSweep s t a cs (fun p ds => thinVertex s u b c (fun q j => H p ds q j))=
      thinVertex s u b c (fun q j => thinSweep s t a cs (fun p ds => H p ds q j)) := by
  unfold thinVertex
  apply thin_linear

theorem thin_train (s u v : K) (a b : Fin 2) (cs : TaggedWord K) (F : Fin 2 → Fin 2 → ThinWave K) :
    thinVertex s u a b (fun p q => thinSweep s (u*v) p cs (fun P ws =>
      thinSweep s v q ws (fun Q ds => F P Q ds)))=
    thinSweep s v b cs (fun Q ws => thinSweep s (u*v) a ws (fun P ds =>
      thinVertex s u P Q (fun i j => F i j ds))) := by
  induction cs generalizing a b F with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨z,c⟩ := c
    simp only [thinSweep,mul_div_assoc]
    simp_rw [thin_slide]
    rw [thin_yang_baxter]
    congr 1
    funext j l
    congr 1
    funext p r
    exact ih p j (fun i h ds => F i h ((z,r)::ds))

end Baxter.XYZ.Honeycomb.Bethe
