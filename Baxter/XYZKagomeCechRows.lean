/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechLaurent
import Baxter.XYZLattices
import Baxter.XYZCechKoszul

/-! Multiplication by the trilinear rows on finite Laurent
Čech cochains of an arbitrary twist. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n x y : ℕ} (e : Fin n ≃ Edge x y)

def rowWidth (v : Cell x y × Bool) (i : Fin n) : ℕ :=
  if e i = honeycombFace v 0 ∨ e i = honeycombFace v 1 ∨ e i = honeycombFace v 2 then 1 else 0

def rowPower (v : Cell x y × Bool) (j : Triple) (i : Fin n) : ℕ :=
  if e i = honeycombFace v 0 then j.1.toNat
  else if e i = honeycombFace v 1 then j.2.1.toNat
  else if e i = honeycombFace v 2 then j.2.2.toNat
  else 0

theorem rowPower_le (v : Cell x y × Bool) (j : Triple) (i : Fin n) :
    rowPower e v j i ≤ rowWidth e v i := by
  classical
  unfold rowWidth rowPower
  split_ifs with h0 h1 h2 h3 <;>
    first | exact Bool.toNat_le _ | omega | tauto

def physicalCechRow (z : ℂ) (d : LaurentIndex n) (v : Cell x y × Bool) (p : Bool) :
    (laurentColumn d).space →ₗ[ℂ] (laurentColumn (addPowers d (rowWidth e v))).space :=
  ∑ j : Triple, rows z p j • multiplyMonomial d (rowWidth e v) (rowPower e v j) (rowPower_le e v j)

theorem physicalCechRow_chain (z : ℂ) (d : LaurentIndex n) (v : Cell x y × Bool) (p : Bool)
    (a : (laurentColumn d).space) :
    (laurentColumn (addPowers d (rowWidth e v))).D (physicalCechRow e z d v p a) =
      physicalCechRow e z d v p ((laurentColumn d).D a) := by
  simp only [physicalCechRow,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (rows z p j • ·) (multiplyMonomial_chain d _ _ (rowPower_le e v j) a)

def numberedFace (v : Cell x y × Bool) : Face (Fin n) := (honeycombFace v).trans e.symm.toEmbedding

theorem rowPower_exponent (v : Cell x y × Bool) (j : Triple) :
    (fun i => (rowPower e v j i : ℤ)) = faceExponent (numberedFace e v) j := by
  funext i
  have h (k : Fin 3) : i=numberedFace e v k ↔ e i=honeycombFace v k := e.eq_symm_apply
  have bit (b : Bool) : (b.toNat : ℤ)=(if b then 1 else 0) := by cases b <;> rfl
  unfold rowPower faceExponent insertFace
  simp only [h]
  by_cases h0 : e i=honeycombFace v 0
  · simpa only [if_pos h0] using bit j.1
  by_cases h1 : e i=honeycombFace v 1
  · simpa only [if_neg h0,if_pos h1] using bit j.2.1
  by_cases h2 : e i=honeycombFace v 2
  · simpa only [if_neg h0,if_neg h1,if_pos h2] using bit j.2.2
  · simp only [if_neg h0,if_neg h1,if_neg h2]; rfl

theorem sample_physicalCechRow (z : ℂ) (d : LaurentIndex n) (v : Cell x y × Bool) (p : Bool)
    (a : (laurentColumn d).space) (cell : List (Option Bool)) :
    sample (addPowers d (rowWidth e v)) cell (physicalCechRow e z d v p a) =
      equation z (numberedFace e v) p (sample d cell a) := by
  simp only [physicalCechRow,equation,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,LinearEquiv.coe_coe]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (rows z p j • ·) ((sample_monomial d _ _ (rowPower_le e v j) cell a).trans
    (congrArg (fun k => translate k (sample d cell a)) (rowPower_exponent e v j)))

/-- Multiplication between the named multidegrees of two adjacent
Koszul summands. -/
def rowBetween (z : ℂ) (v : Cell x y × Bool) (p : Bool) (d d' : LaurentIndex n)
    (hw : d'=addPowers d (rowWidth e v)) : (laurentColumn d).space →ₗ[ℂ] (laurentColumn d').space := by
  subst d'
  exact physicalCechRow e z d v p

theorem sample_rowBetween (z : ℂ) (v : Cell x y × Bool) (p : Bool) (d d' : LaurentIndex n)
    (hw : d'=addPowers d (rowWidth e v)) (a : (laurentColumn d).space) (cell) :
    sample d' cell (rowBetween e z v p d d' hw a) = equation z (numberedFace e v) p (sample d cell a) := by
  subst d'
  exact sample_physicalCechRow e z d v p a cell

theorem rowBetween_chain (z : ℂ) (v : Cell x y × Bool) (p : Bool) (d d' : LaurentIndex n)
    (hw : d'=addPowers d (rowWidth e v)) (a : (laurentColumn d).space) :
    (laurentColumn d').D (rowBetween e z v p d d' hw a) =
      rowBetween e z v p d d' hw ((laurentColumn d).D a) := by
  subst d'
  exact physicalCechRow_chain e z d v p a

/-- Physical Koszul squares cancel cell by cell on the whole product cover. -/
theorem rowBetween_commute (z : ℂ) (v u : Cell x y × Bool) (p q : Bool)
    (d dv du d' : LaurentIndex n) (hv : dv=addPowers d (rowWidth e v))
    (hu : du=addPowers d (rowWidth e u)) (hv' : d'=addPowers du (rowWidth e v))
    (hu' : d'=addPowers dv (rowWidth e u)) (a : (laurentColumn d).space) :
    rowBetween e z v p du d' hv' (rowBetween e z u q d du hu a) =
      rowBetween e z u q dv d' hu' (rowBetween e z v p d dv hv a) := by
  apply sample_ext (d:=d')
  intro cell
  rw [sample_rowBetween e z v p du d',sample_rowBetween e z u q d du,
    sample_rowBetween e z u q dv d',sample_rowBetween e z v p d dv]
  exact equation_comm z (numberedFace e v) (numberedFace e u) p q (sample d cell a)

end Baxter.XYZ.Cech
