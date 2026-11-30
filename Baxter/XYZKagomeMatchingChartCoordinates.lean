/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationBranches
import Baxter.XYZKagomePhysicalGerms

/-! Physical matching-chart coordinates, over arbitrary coefficient
rings, including all of the original ambient spin sites. -/
noncomputable section
namespace Baxter.XYZ.Collision
open Honeycomb

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]
abbrev MatchingCycle (M : Matching x y) := (complementGraph M).ConnectedComponent

def spinCycle (M : Matching x y) (j : Edge x y) : MatchingCycle M :=
  (complementGraph M).connectedComponentMk (j.1,false)

def chartBit (M : Matching x y) (j : Edge x y) : Fin 3 := (reference M).val.val j

omit [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)] in
theorem incidence_cycle (M : Matching x y) (v : Cell x y × Bool) (i : Fin 3)
    (h : honeycombFace v i∉M.val) :
    spinCycle M (honeycombFace v i)=(complementGraph M).connectedComponentMk v := by
  obtain ⟨u,b⟩ := v
  cases b
  · rfl
  · apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    exact ⟨_,h,Or.inl ⟨rfl,Prod.ext (white_inverse u i).symm rfl⟩⟩

theorem exists_cycle_coordinate (M : Matching x y) (C : MatchingCycle M) :
    ∃ j : Edge x y,chartBit M j=1 ∧ spinCycle M j=C := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | _ v =>
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective ((reference M).val.property v) 1
    refine ⟨honeycombFace v i,hi,incidence_cycle M v i ?_⟩
    intro hm
    have h := (zero_iff (reference M) _).mpr hm
    change (reference M).val.val (honeycombFace v i)=1 at hi
    rw [hi] at h
    contradiction

def cycleEdge (M : Matching x y) (C : MatchingCycle M) := Classical.choose (exists_cycle_coordinate M C)

theorem cycleEdge_spec (M : Matching x y) (C : MatchingCycle M) :
    chartBit M (cycleEdge M C)=1 ∧ spinCycle M (cycleEdge M C)=C :=
  Classical.choose_spec (exists_cycle_coordinate M C)


variable {R : Type*} [CommRing R] [Algebra ℂ R]

def matchingCoordinates (M : Matching x y) (b S : R) (u : MatchingCycle M → R) (j : Edge x y) : R :=
  if chartBit M j=0 then b else if chartBit M j=1 then u (spinCycle M j) else S-u (spinCycle M j)

omit [Algebra ℂ R] in
/-- Eliminating the two affine equations at a distinguished spin produces
the sum and product of the two residual spins. -/
theorem residual_coefficients (z b S P : R) (regular : Function.Injective ((1-z*b^2)*·))
    (hs : (1-z*b^2)*S=b*(z^2-1)) (hp : (1-z*b^2)*P=b^2-z) :
    z+b*S+P=0 ∧ b+S+z*b*P=0 := by
  constructor <;> apply regular <;> dsimp only <;> rw [mul_zero]
  · linear_combination b*hs+hp
  · linear_combination hs+z*b*hp

/-- The cycle-coordinate chart obeys both ambient physical rows at
every vertex over any coefficient ring, including nonreduced test rings. -/
theorem matching_coordinates_physical (M : Matching x y) (z b S P : R) (u : MatchingCycle M → R)
    (hf : z+b*S+P=0) (hg : b+S+z*b*P=0) (quad : ∀ C,u C^2-S*u C+P=0) :
    VertexCondition z (matchingCoordinates M b S u) := by
  intro v
  let C := (complementGraph M).connectedComponentMk v
  let π := Equiv.ofBijective ((reference M).val.val ∘ honeycombFace v)
    (Finite.injective_iff_bijective.mp ((reference M).val.property v))
  let g : Fin 3 → R := ![b,u C,S-u C]
  have eq : matchingCoordinates M b S u ∘ honeycombFace v=g ∘ π := by
    funext i
    let j := honeycombFace v i
    have atj : π i=chartBit M j := rfl
    change matchingCoordinates M b S u j=g (π i)
    rw [atj]
    by_cases h0 : chartBit M j=0
    · simp [matchingCoordinates,h0,g]
    have nc : j∉M.val := fun h => h0 ((zero_iff (reference M) j).mpr h)
    have ec : spinCycle M j=C := incidence_cycle M v i nc
    rw [matchingCoordinates,if_neg h0,ec]
    generalize ht : chartBit M j=d at *
    fin_cases d <;> simp_all [g]
  rw [eq,(ordered_row_eq z g π).1,(ordered_row_eq z g π).2]
  change z+b*u C+u C*(S-u C)+(S-u C)*b=0 ∧ b+u C+(S-u C)+z*b*u C*(S-u C)=0
  constructor
  · linear_combination hf-quad C
  · linear_combination hg-z*b*quad C

end Baxter.XYZ.Collision
