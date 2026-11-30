/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheVertex

/-! Open monodromies as finite row contractions. The local Yang--Baxter
identity transports a crossing through an arbitrary list of physical sites. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {A : Type*} [CommRing A]

def sweep (s t : A) (a : Fin 3) : List (Fin 3) → (Fin 3 → List (Fin 3) → A) → A
  | [],F => F a []
  | c::cs,F => applyVertex s t a c (fun p j => sweep s t p cs (fun q w => F q (j::w)))

theorem sweep_linear (s t l r : A) (a : Fin 3) (cs : List (Fin 3)) (F G : Fin 3 → List (Fin 3) → A) :
    sweep s t a cs (fun q w => l*F q w+r*G q w)=l*sweep s t a cs F+r*sweep s t a cs G := by
  induction cs generalizing a F G with
  | nil => rfl
  | cons c cs ih =>
    simp only [sweep,applyVertex]
    rw [ih,ih]
    ring

theorem sweep_slide (s t u : A) (a : Fin 3) (cs : List (Fin 3)) (b c : Fin 3)
    (H : Fin 3 → List (Fin 3) → Fin 3 → Fin 3 → A) :
    sweep s t a cs (fun p ds => applyVertex s u b c (fun q j => H p ds q j))=
      applyVertex s u b c (fun q j => sweep s t a cs (fun p ds => H p ds q j)) := by
  unfold applyVertex
  apply sweep_linear

/-- The full RTT relation for all open rows, with the same spectral
parameters and index orientation as the physical cylinder. -/
theorem train (s u v : A) (a b : Fin 3) (cs : List (Fin 3)) (F : Fin 3 → Fin 3 → List (Fin 3) → A) :
    applyVertex s u a b (fun p q => sweep s (u*v) p cs (fun P ws =>
      sweep s v q ws (fun Q ds => F P Q ds)))=
    sweep s v b cs (fun Q ws => sweep s (u*v) a ws (fun P ds =>
      applyVertex s u P Q (fun i j => F i j ds))) := by
  induction cs generalizing a b F with
  | nil => rfl
  | cons c cs ih =>
    simp only [sweep]
    simp_rw [sweep_slide]
    rw [yang_baxter]
    congr 1
    funext j l
    congr 1
    funext p r
    exact ih p j (fun i h ds => F i h (r::ds))

end Baxter.XYZ.Honeycomb.Bethe
