/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeRefinementSymbols
import Baxter.XYZKagomeSubsetKoszul
import Baxter.XYZKagomeCellRestriction
import Baxter.XYZKagomeCechExterior

/-! The refinement square before chart support is imposed. All four
entries are finite Laurent arrays in the same homogeneous coordinates. -/
noncomputable section
namespace Baxter.XYZ.Cech
open LocalKoszul

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

abbrev RawArray (n k : ℕ) := ExteriorArray k (TorusAlgebra n)
abbrev RawSquare (n k : ℕ) := RawArray n k × RawArray n k × RawArray n k × RawArray n k

def rawRows (z : ℂ) (i : Fin k) : TorusAlgebra n := chartLaurentMap e false (rowAt x y z false (index i))

def rawD (z : ℂ) (a : RawArray n k) := LocalKoszul.arrayD (rawRows e index z) a

def squareD (z : ℂ) (a : RawSquare n k) : RawSquare n k :=
  (rawD e index z a.1,a.1-rawD e index z a.2.1,a.1-rawD e index z a.2.2.1,
    a.2.2.1-a.2.1+rawD e index z a.2.2.2)

def rawParity (a : RawArray n k) : RawArray n k := fun s => (-1:ℂ)^s.card • a s

def squareParity (a : RawSquare n k) : RawSquare n k :=
  (rawParity a.1,-rawParity a.2.1,-rawParity a.2.2.1,rawParity a.2.2.2)

def rawAllowed (t : Fin n → Option Bool) (a : RawArray n k) :=
  ∀ s,(a s).coeff∈cellLaurent (spinTwist e index s) (List.ofFn t)

def squareAllowed (c : Fin n → Option Bool) (a : RawSquare n k) :=
  rawAllowed e index c a.1 ∧ rawAllowed e index (principalCell false c) a.2.1 ∧
  rawAllowed e index (principalCell true c) a.2.2.1 ∧ rawAllowed e index (fun _ => none) a.2.2.2

end Baxter.XYZ.Cech
