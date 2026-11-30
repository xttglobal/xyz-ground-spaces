/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZSpaces
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Matrix
namespace Baxter.XYZ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The physical contraction by one forbidden row, with a fixed spectator
word. Keeping both parity labels gives the two white or black generators. -/
def faceFunctional (z : ℂ) (f : Face ι) (s : Word (Outside f)) (p : Bool) :
    Module.Dual ℂ (Word ι → ℂ) :=
  (LinearMap.proj p).comp ((rows z).mulVecLin.comp
    (LinearMap.funLeft ℂ ℂ fun j => (split f).symm (j,s)))

omit [Fintype ι] in
private theorem faceFunctional_apply (z : ℂ) (f : Face ι) (s : Word (Outside f))
    (p : Bool) (v : Word ι → ℂ) :
    faceFunctional z f s p v = (rows z *ᵥ (fun j => v ((split f).symm (j,s)))) p := rfl

variable (x y : ℕ) [NeZero x] [NeZero y]

abbrev Covector (x y : ℕ) := Module.Dual ℂ (Word (Edge x y) → ℂ)

def physicalRows (z : ℝ) (side : Bool) : Submodule ℂ (Covector x y) :=
  Submodule.span ℂ { l | ∃ (u : Cell x y) (s : Word (Outside (honeycombFace (u,side)))) (p : Bool),
    l = faceFunctional z (honeycombFace (u,side)) s p }

theorem mem_kagomeGround_iff_rows (z : ℝ) (v : Word (Edge x y) → ℂ) :
    v ∈ kagomeGround x y z ↔ ∀ (u : Cell x y × Bool) (s : Word (Outside (honeycombFace u)))
      (p : Bool), faceFunctional z (honeycombFace u) s p v = 0 := by
  have he : kagomeEnergy x y z = (Fintype.card (Cell x y × Bool) : ℂ) * e z := by
    simp [kagomeEnergy, exchangeSum, e, XYZTriangle.energy, Fintype.card_prod, ZMod.card]
    ring
  rw [kagomeGround, mem_energySpace, kagomeH, he, volume_energy_iff]
  constructor
  · intro h u s p
    exact congrFun ((lift_zero_iff_rows z _ v).mp (h u) s) p
  · intro h u
    apply (lift_zero_iff_rows z _ v).mpr
    intro s
    exact funext (h u s)

omit [NeZero x] [NeZero y] in
theorem physicalRows_coannihilator (z : ℝ) (side : Bool) (v : Word (Edge x y) → ℂ) :
    v ∈ (physicalRows x y z side).dualCoannihilator ↔
      ∀ (u : Cell x y) (s : Word (Outside (honeycombFace (u,side)))) (p : Bool),
        faceFunctional z (honeycombFace (u,side)) s p v = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h u s p
    exact h _ (Submodule.subset_span ⟨u,s,p,rfl⟩)
  · intro h l hl
    change l ∈ LinearMap.ker (Module.Dual.eval ℂ _ v)
    revert hl l
    apply Submodule.span_le.mpr
    rintro _ ⟨u,s,p,rfl⟩
    exact h u s p

/-- The full physical annihilator is exactly the sum of the two spaces of
forbidden trilinear equations multiplied by arbitrary spectator covectors. -/
theorem kagomeGround_annihilator (z : ℝ) :
    (kagomeGround x y z).dualAnnihilator = physicalRows x y z false ⊔ physicalRows x y z true := by
  let S := physicalRows x y z false ⊔ physicalRows x y z true
  have hg : kagomeGround x y z = S.dualCoannihilator := by
    ext v
    simp only [S, Submodule.dualCoannihilator_sup_eq, Submodule.mem_inf,
      physicalRows_coannihilator, mem_kagomeGround_iff_rows]
    constructor
    · intro h; exact ⟨fun u => h (u,false), fun u => h (u,true)⟩
    · rintro ⟨hB,hW⟩ ⟨u, _ | _⟩
      · exact hB u
      · exact hW u
  rw [hg, Subspace.dualCoannihilator_dualAnnihilator_eq]

/-- The dual ground space is the cokernel of the physical forbidden rows. -/
def kagomeDualQuotient (z : ℝ) :
    (Covector x y ⧸ (physicalRows x y z false ⊔ physicalRows x y z true)) ≃ₗ[ℂ]
      Module.Dual ℂ (kagomeGround x y z) :=
  (Submodule.quotEquivOfEq _ _ (kagomeGround_annihilator x y z).symm).trans
    (Subspace.quotAnnihilatorEquiv (kagomeGround x y z))

end Baxter.XYZ
