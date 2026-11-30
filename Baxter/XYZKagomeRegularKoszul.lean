/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-! Local Koszul exactness on a regular sequence, proved by successively
adjoining the two-term multiplication complexes. -/
noncomputable section
namespace Baxter.XYZ.LocalKoszul

variable {R : Type*} [CommRing R]

universe u

structure Augmented (R : Type u) [CommRing R] where
  V : ModuleCat.{u} R
  D : V →ₗ[R] V
  aug : V →ₗ[R] R
  square (v : V) : D (D v) = 0
  lift (r : R) : V
  lift_cycle (r : R) : D (lift r) = 0
  lift_aug (r : R) : aug (lift r) = r

def Augmented.point (R : Type*) [CommRing R] : Augmented R where
  V := ModuleCat.of R R
  D := 0
  aug := LinearMap.id
  square _ := rfl
  lift := id
  lift_cycle _ := rfl
  lift_aug _ := rfl

def Augmented.adjoin (C : Augmented R) (f : R) : Augmented R where
  V := ModuleCat.of R (C.V × C.V)
  D := ((C.D.comp (LinearMap.fst R C.V C.V)) + f • (LinearMap.snd R C.V C.V)).prod
    ((-C.D).comp (LinearMap.snd R C.V C.V))
  aug := C.aug.comp (LinearMap.fst R C.V C.V)
  square v := by simp [C.square]
  lift r := (C.lift r,0)
  lift_cycle r := by simp [C.lift_cycle]
  lift_aug r := C.lift_aug r

/-- Exactness with the physical augmentation, across every Koszul degree.
The differential is on the direct sum of all degrees. -/
def Resolves (C : Augmented R) (I : Ideal R) :=
  ∀ v : C.V, C.D v=0 → (C.aug v∈I ↔ ∃ w, C.D w=v)

private theorem adjoin_resolves (C : Augmented R) (I : Ideal R) (f : R)
    (H : Resolves C I) (regular : ∀ r : R, f*r∈I → r∈I) :
    Resolves (C.adjoin f) (I ⊔ Ideal.span {f}) := by
  rintro ⟨x,y⟩ hxy
  have hx : C.D x + f • y = 0 := congrArg Prod.fst hxy
  have hny : -(C.D y)=0 := congrArg Prod.snd hxy
  have hy : C.D y=0 := neg_eq_zero.mp hny
  have hbd (v : C.V) : C.aug (C.D v) ∈ I := (H _ (C.square v)).mpr ⟨v,rfl⟩
  have fy : f*C.aug y ∈ I := by
    have h := congrArg C.aug hx
    simp only [map_add,map_smul,map_zero,smul_eq_mul] at h
    rw [eq_neg_of_add_eq_zero_right h]
    exact I.neg_mem (hbd x)
  obtain ⟨z,hz⟩ := (H y hy).mp (regular _ fy)
  constructor
  · intro ha
    change C.aug x ∈ I ⊔ Ideal.span {f} at ha
    obtain ⟨r,hr,s,hs,he⟩ := Submodule.mem_sup.mp ha
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hs
    let c := C.lift (s + C.aug z)
    let x' := x+f • z-f • c
    have hc : C.D c=0 := C.lift_cycle _
    have hx' : C.D x'=0 := by simp [x',hz,hc,hx]
    have hu : C.aug x'= r := by
      simp only [x',map_sub,map_add,map_smul,smul_eq_mul,c,C.lift_aug,← he]
      ring
    obtain ⟨w,hw⟩ := (H _ hx').mp (hu ▸ hr)
    refine ⟨(w,c-z),?_⟩
    apply Prod.ext
    · change C.D w + f • (c-z) = x
      rw [hw,smul_sub]
      dsimp [x']
      abel
    · change -C.D (c-z) = y
      simp [hc,hz]
  · rintro ⟨⟨a,b⟩,he⟩
    change C.aug x ∈ I ⊔ Ideal.span {f}
    have hx' : C.D a+f • b=x := congrArg Prod.fst he
    rw [←hx',map_add,map_smul,smul_eq_mul]
    exact Submodule.add_mem_sup (hbd a) (Ideal.mem_span_singleton.mpr ⟨C.aug b,rfl⟩)

def complex (R : Type*) [CommRing R] : List R → Augmented R
  | [] => .point R
  | f :: tail => (complex R tail).adjoin f

def generated : List R → Ideal R
  | [] => ⊥
  | f :: tail => generated tail ⊔ Ideal.span {f}

def Regular : List R → Prop
  | [] => True
  | f :: tail => Regular tail ∧ ∀ r : R, f*r∈generated tail → r∈generated tail

theorem regular_resolution {l : List R} (hl : Regular l) :
    Resolves (complex R l) (generated l) := by
  induction l with
  | nil =>
    intro v _
    change v = 0 ↔ ∃ _ : R, (0 : R) = v
    exact ⟨fun h => ⟨0,h.symm⟩,fun ⟨_,h⟩ => h.symm⟩
  | cons f tail ih => exact adjoin_resolves _ _ _ (ih hl.1) hl.2

end Baxter.XYZ.LocalKoszul
