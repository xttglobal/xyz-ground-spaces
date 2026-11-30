/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeTwistedSquare
import Baxter.XYZKagomeSubsetResidue

noncomputable section
namespace Baxter.XYZ.Cech

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

private def squareTopCoefficient : RawSquare n k →+ ℂ where
  toFun a := (a.1 Finset.univ).coeff (fun _ => -1)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem facet_has_vertex {t c : SpinCell} (h : CubicalFacet t c) : ∃ b : Bool,some b∈t := by
  induction h with
  | head b c => exact ⟨b,List.mem_cons_self⟩
  | tail a _ ih => obtain ⟨b,hb⟩ := ih; exact ⟨b,List.mem_cons_of_mem _ hb⟩

/-- After the second spin twist the full exterior component has twist −2
in every spin. Its coefficient at all −1 therefore annihilates the
entire fourfold cubical differential on the full overlapping cell. -/
theorem doubled_square_residue (z : ℂ) (w : SpinCell → RawSquare n k)
    (reg : ∀ t,twistedSquareAllowed e index (fun _ => 1) t (w (List.ofFn t))) :
    ((cubicalTotal (squareLinear e index z) squareSign w (List.replicate n none)).1 Finset.univ).coeff
      (fun _ => -1)=0 := by
  classical
  let T : SpinCell := List.replicate n none
  have ht (i : Fin n) : spinTwist e index Finset.univ i=(-3:ℤ) := by
    have h := congrFun (complementary_spin_twist e index ∅) i
    simpa [Finset.compl_empty,negativeTwist,spinTwist] using h
  have facet (t : SpinCell) (h : CubicalFacet t T) : squareTopCoefficient (w t)=0 := by
    have hl : t.length=n := by simpa [T] using h.length
    let u := cellAt t hl
    have hu : List.ofFn u=t := cellAt_list _ _
    obtain ⟨b,hb⟩ := facet_has_vertex h
    rw [←hu,List.mem_ofFn] at hb
    obtain ⟨i,hi⟩ := hb
    change ((w t).1 Finset.univ).coeff (fun _ => -1)=0
    rw [←hu]
    apply (reg u).1 Finset.univ
    intro H
    have hh := (cellWeight_support _ _ _).mp H i
    cases b with
    | false => have hi' := hh.1 hi; simp [cellWeight,hi] at hi'
    | true => have hi' := hh.2 hi; simp [cellWeight,hi,ht] at hi'
  have hb := cellBoundary_hom (squareTopCoefficient (n:=n) (k:=k)) w T
  rw [cellBoundary_congr _ (fun _ => (0:ℂ)) T facet,cellBoundary_zero] at hb
  have hd : rawD e index z (w T).1 Finset.univ=0 := by
    simp [rawD,LocalKoszul.arrayD,LocalKoszul.arrayTerm]
  change ((rawD e index z (w T).1 Finset.univ)+((-1:ℂ)^Finset.univ.card •
    (cellBoundary w T).1 Finset.univ)).coeff (fun _ => -1)=0
  rw [hd,zero_add,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply]
  change _ • squareTopCoefficient (cellBoundary w T)=0
  rw [←hb,smul_zero]

end Baxter.XYZ.Cech

