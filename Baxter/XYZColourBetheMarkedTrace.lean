/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheOuterResidues

/-! Resolving the physical transfer into its finitely many terminal
labels by linearity and the exact normal-ordering formulas. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

def rowFunctional (s : K) (n : ℕ) (u : K) (vs : List K) (F : List (Fin 2) → K) : (K → K) →ₗ[K] Wave K :=
  collect vs F (terminalA s n u)+∑ a : Fin 2,collect vs F (terminalD s n u a a)

theorem rowFunctional_apply (s : K) (n : ℕ) (u : K) (vs : List K) (F : List (Fin 2) → K) (h : K → K) :
    rowFunctional s n u vs F h=markedRow s n u h vs F := by
  simp only [rowFunctional,LinearMap.add_apply,LinearMap.sum_apply,collect_apply,markedRow]
  rfl

theorem marked_trace (s : K) (n : ℕ) (u : K) (vs : List K) (F : List (Fin 2) → K)
    (S : Finset K) (win : Spectators s u vs S) (uniq : (u::vs).Nodup) :
    transferOp s u (tensorWord s n vs F)=∑ v∈S,markedRow s n u (mark v) vs F := by
  classical
  let T := rowFunctional s n u vs F
  let g : K → K := ∑ v∈S,mark v
  have one (v : K) (hv : v∈S) : g v=1 := by simp [g,mark,hv]
  have point (xs : Rapidities K) (e : xs.map Prod.fst=vs) (q : K × Fin 2) (hq : q∈xs) :
      q.1∈S := win.roots _ (e ▸ List.mem_map_of_mem hq)
  have reg (xs : Rapidities K) (e : xs.map Prod.fst=vs) : regularOrder s u xs :=
    regular_packet s S u xs win.external (point xs e) (e ▸ uniq) win.nz win.cross
  have A : collect vs F (fun xs => orderA s n g u xs)=diagonal s u (tensorWord s n vs F) := by
    rw [collect_congr vs F _ _ (fun xs e =>
      (orderA_congr s n u g 1 xs (one _ win.external) (fun q hq => one _ (point xs e q hq))).trans (orderA_actual s n u xs (reg xs e)).symm),←collect_map]
    rfl
  have D (a : Fin 2) : collect vs F (fun xs => orderD s n g u a a xs)=lower s u a a (tensorWord s n vs F) := by
    rw [collect_congr vs F _ _ (fun xs e =>
      (orderD_congr s n u a a g 1 xs (one _ win.external) (fun q hq => one _ (point xs e q hq))).trans (orderD_actual s n u a a xs (reg xs e)).symm),←collect_map]
    rfl
  calc
    _=markedRow s n u g vs F := by
      rw [markedRow,A]
      simp_rw [D]
      simp only [transferOp,Fin.sum_univ_succ,LinearMap.add_apply,LinearMap.sum_apply]
    _=T g := (rowFunctional_apply s n u vs F g).symm
    _=_ := by simp only [g,map_sum,T,rowFunctional_apply]

end Baxter.XYZ.Honeycomb.Bethe
