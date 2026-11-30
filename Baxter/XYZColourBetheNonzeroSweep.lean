/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

/-! A row in homogeneous gradation with one factor of the deformation
removed at every site whose input colour is zero. The site parameter
at position k is X k, so the original spectral sixth power is r * X k. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

def normStraight {d : ℕ} (r X : K) (a c : Fin (d+2)) : K :=
  (if c=0 then 1 else r)*(if a=c then X-r else r*X-1)

def normExchange {d : ℕ} (r X : K) (a c : Fin (d+2)) : K :=
  if a=c then 0 else if a<c then 1-r^2 else
    (if c=0 then 1 else r)*X*(1-r^2)

def normSweep {d : ℕ} (r : K) (X : ℕ → K) (k : ℕ) (a : Fin (d+2)) :
    List (Fin (d+2)) → (Fin (d+2) → List (Fin (d+2)) → K) → K
  | [], F => F a []
  | c::cs, F =>
      normStraight r (X k) a c * normSweep r X (k+1) a cs (fun b ds => F b (c::ds)) +
      normExchange r (X k) a c * normSweep r X (k+1) c cs (fun b ds => F b (a::ds))

def normVac {d : ℕ} (cs : List (Fin (d+2))) : K :=
  if ∀ c∈cs,c=0 then 1 else 0

def normInner (r : K) (tags : ℕ → K) : List K → List (Fin 2) → K
  | [], cs => normVac cs
  | y::ys, cs => normSweep r (fun k => y / tags k) 0 0 cs
      (fun b ds => if b=1 then normInner r tags ys ds else 0)

/-- The accumulator holds the colours of the consumed first-level roots in
reverse order, as required by the nested monodromy. -/
def normOuter (r : K) (F : List (Fin 2) → K) :
    List K → List (Fin 2) → List (Fin 3) → K
  | [], bs, cs => F bs * normVac cs
  | x::xs, bs, cs => normSweep r (fun _ => x) 0 0 cs
      (fun b ds => Fin.cases 0 (fun j => normOuter r F xs (j::bs) ds) b)

def normNested (r : K) (xs ys : List K) (cs : List (Fin 3)) : K :=
  normOuter r (normInner r (fun k => xs.reverse[k]?.getD 1) ys) xs [] cs

end Baxter.XYZ.Honeycomb.Bethe
