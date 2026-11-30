/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourMonodromy
import Mathlib.Tactic.Ring

/-! The polynomial trigonometric three-colour R-matrix in the principal
gradation. The two arguments are s=exp(-gamma/3) and t=exp(theta/3).
The homogeneous honeycomb point is t=s. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {A : Type*} [CommRing A]

def straight (s t : A) (a b : Fin 3) : A :=
  if a=b then t^6-s^6 else s^3*(t^6-1)

def exchange (s t : A) (a b : Fin 3) : A :=
  if a=b then 0 else (1-s^6)*(if b=a+1 then t^2 else t^4)

def vertex (s t : A) (a b d w : Fin 3) : A :=
  (if d=a ∧ w=b then straight s t a b else 0)+(if d=b ∧ w=a then exchange s t a b else 0)

def applyVertex (s t : A) (a b : Fin 3) (f : Fin 3 → Fin 3 → A) : A :=
  straight s t a b*f a b+exchange s t a b*f b a

theorem applyVertex_sum (s t : A) (a b : Fin 3) (f : Fin 3 → Fin 3 → A) :
    applyVertex s t a b f=∑ d,∑ w,vertex s t a b d w*f d w := by
  simp only [vertex,add_mul,Finset.sum_add_distrib]
  simp [ite_mul,applyVertex,ite_and]

private theorem colours (a : Fin 3) : a=0 ∨ a=1 ∨ a=2 := by omega

set_option maxHeartbeats 2500000 in
/-- The three local operators satisfy the spectral Yang--Baxter relation
over every commutative ring, without divisions at exceptional parameters. -/
theorem yang_baxter (s u v : A) (f : Fin 3 → Fin 3 → Fin 3 → A) (a b c : Fin 3) :
    applyVertex s u a b (fun i j => applyVertex s (u*v) i c (fun p r =>
      applyVertex s v j r (fun q t => f p q t)))=
    applyVertex s v b c (fun j l => applyVertex s (u*v) a l (fun p r =>
      applyVertex s u p j (fun h q => f h q r))) := by
  rcases colours a with rfl|rfl|rfl <;> rcases colours b with rfl|rfl|rfl <;> rcases colours c with rfl|rfl|rfl <;>
    simp (config := {decide := true}) only [applyVertex,straight,exchange,if_true,if_false] <;> ring

/-- The homogeneous-gradation weights have exchange numerators 1-Q and
Z(1-Q), where Q=s^6 and Z=t^6. The principal change of gradation is
a gauge transformation on the horizontal colour. -/
def homogeneousVertex (s Z : A) (a b d w : Fin 3) : A :=
  (if d=a ∧ w=b then (if a=b then Z-s^6 else s^3*(Z-1)) else 0)+
  (if d=b ∧ w=a ∧ a≠b then (1-s^6)*(if a<b then 1 else Z) else 0)

theorem vertex_gauge (s t : A) (a b d w : Fin 3) :
    t^(2*a.val)*vertex s t a b d w=t^(2*d.val)*homogeneousVertex s (t^6) a b d w := by
  by_cases h : d=a ∧ w=b
  · obtain ⟨hd,hw⟩ := h
    subst d; subst w
    by_cases he : a=b <;> simp [vertex,straight,exchange,homogeneousVertex,he,eq_comm]
  · by_cases h' : d=b ∧ w=a
    · obtain ⟨hd,hw⟩ := h'
      subst d; subst w
      rcases colours a with rfl|rfl|rfl <;> rcases colours b with rfl|rfl|rfl <;>
        simp (config := {decide := true}) [vertex,straight,exchange,homogeneousVertex] <;> ring
    · simp [vertex,homogeneousVertex,h,h',and_assoc.symm]

def normalizedVertex (s : A) (a b d w : Fin 3) : A :=
  if a=b then 0 else
    (if d=a ∧ w=b then s else 0)-(if d=b ∧ w=a then if b=a+1 then 1 else s^2 else 0)

theorem homogeneous_point (s : A) (a b d w : Fin 3) :
    vertex s s a b d w=(-(s^2)*(1-s^6))*normalizedVertex s a b d w := by
  by_cases hab : a=b
  · subst b
    simp [vertex,straight,exchange,normalizedVertex]
  · simp only [vertex,straight,exchange,normalizedVertex,if_neg hab]
    split_ifs <;> ring

end Baxter.XYZ.Honeycomb.Bethe
