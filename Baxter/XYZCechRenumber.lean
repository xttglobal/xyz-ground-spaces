/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechPhysicalOrigin

noncomputable section
namespace Baxter.XYZ.Cech

variable {I J : Type} (e : I ≃ J)

def namePower : Monomial I ≃ Monomial J where
  toFun f := f ∘ e.symm
  invFun g := g ∘ e
  left_inv f := by funext i; simp
  right_inv f := by funext j; simp

def nameLaurent : Laurent I ≃ₗ[ℂ] Laurent J := Finsupp.domLCongr (namePower e)

theorem nameLaurent_apply (f : Laurent I) (v : Monomial J) : nameLaurent e f v = f (v ∘ e) := rfl

theorem name_support (d : Monomial J) (f : Laurent I) :
    nameLaurent e f ∈ Supported (closedBox d) ↔ f ∈ Supported (closedBox (d ∘ e)) := by
  rw [Finsupp.mem_supported',Finsupp.mem_supported']
  constructor
  · intro h k hk
    have H := h (k ∘ e.symm) (fun he => hk (fun i => by simpa using he (e i)))
    simpa [nameLaurent_apply,Function.comp_assoc] using H
  · intro h k hk
    apply h
    intro he
    apply hk
    intro j
    simpa [namePower] using he (e.symm j)

def nameSections (d : Monomial J) :
    Supported (closedBox (d ∘ e)) ≃ₗ[ℂ] Supported (closedBox d) where
  toFun f := ⟨nameLaurent e f.val,(name_support e d _).mpr f.property⟩
  invFun g := ⟨(nameLaurent e).symm g.val,(name_support e d _).mp (by simp)⟩
  left_inv f := Subtype.ext ((nameLaurent e).left_inv f.val)
  right_inv g := Subtype.ext ((nameLaurent e).right_inv g.val)
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (map_smul ..)

variable [DecidableEq I] [DecidableEq J]

theorem pulled_twist (f : Face J) :
    spectatorTwist (f.trans e.symm.toEmbedding) = spectatorTwist f ∘ e := by
  funext i
  have h : i ∈ Set.range (f.trans e.symm.toEmbedding) ↔ e i ∈ Set.range f := by
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j,by simp⟩
    · rintro ⟨j,h⟩
      exact ⟨j,by change e.symm (f j)=i; rw [h,Equiv.symm_apply_apply]⟩
  simp [spectatorTwist,h]

theorem pulled_equation (z : ℂ) (f : Face J) (p : Bool) (v : Laurent I) :
    nameLaurent e (equation z (f.trans e.symm.toEmbedding) p v) =
      equation z f p (nameLaurent e v) := by
  ext k
  simp only [nameLaurent_apply,equation_coeff]
  apply Finset.sum_congr rfl
  intro t _
  congr 2
  funext i
  have hh (a : Fin 3) : i=(f.trans e.symm.toEmbedding) a ↔ e i=f a := e.eq_symm_apply
  simp only [Pi.sub_apply,Function.comp_apply,faceExponent,insertFace,hh]

end Baxter.XYZ.Cech
