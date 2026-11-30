/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZVolume

noncomputable section
open Matrix
namespace Baxter.XYZ

variable {A : Type*} [Fintype A] [DecidableEq A]

def agreeOff (a b : A) (s t : Word A) : Prop := ∀ i, i ≠ a → i ≠ b → s i = t i

/-- The physical two-site XYZ interaction, tensored with identity on every
spectator. Matrix entries use the single-spin operators sx, sy, sz. -/
def bondAt (Jx Jy Jz : ℂ) (a b : A) : Matrix (Word A) (Word A) ℂ := by
  classical
  exact fun s t => if agreeOff a b s t then bond Jx Jy Jz (s a) (s b) (t a) (t b) else 0

omit [Fintype A] [DecidableEq A] in
theorem bondAt_comm (Jx Jy Jz : ℂ) (a b : A) : bondAt Jx Jy Jz a b = bondAt Jx Jy Jz b a := by
  ext s t
  have hi : agreeOff a b s t ↔ agreeOff b a s t :=
    ⟨fun h i hb ha => h i ha hb,fun h i ha hb => h i hb ha⟩
  classical
  by_cases he : agreeOff a b s t
  · simp only [bondAt, if_pos he, if_pos (hi.mp he),bond]
    ring
  · simp only [bondAt,if_neg he,if_neg (mt hi.mpr he)]

omit [Fintype A] in
private theorem off_face_iff (f : Face A) {a b c : Fin 3} (ht : ∀ j, j=a ∨ j=b ∨ j=c)
    (hca : c ≠ a) (hcb : c ≠ b) (s t : Word A) :
    agreeOff (f a) (f b) s t ↔ (split f s).2 = (split f t).2 ∧ s (f c)=t (f c) := by
  constructor
  · intro he
    exact ⟨funext (fun j => he j (fun h => j.2 ⟨a,h.symm⟩) (fun h => j.2 ⟨b,h.symm⟩)),
      he _ (f.injective.ne hca) (f.injective.ne hcb)⟩
  · rintro ⟨hs,hc⟩ i ha hb
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hi
      rcases ht j with rfl|rfl|rfl
      · exact (ha rfl).elim
      · exact (hb rfl).elim
      · exact hc
    · exact congrFun hs ⟨i,hi⟩

theorem face_is_sum_of_bonds (f : Face A) (Jx Jy Jz : ℂ) :
    liftFace f (triangle Jx Jy Jz) =
      bondAt Jx Jy Jz (f 0) (f 1) + bondAt Jx Jy Jz (f 1) (f 2) + bondAt Jx Jy Jz (f 2) (f 0) := by
  classical
  ext s t
  have h01 := off_face_iff f (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide) s t
  have h12 := off_face_iff f (a:=1) (b:=2) (c:=0) (by decide) (by decide) (by decide) s t
  have h20 := off_face_iff f (a:=2) (b:=0) (c:=1) (by decide) (by decide) (by decide) s t
  by_cases hsp : (split f s).2 = (split f t).2
  · simp only [liftFace, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.add_apply, triangle, bondAt, h01,h12,h20,hsp,if_true,mul_one,true_and]
    simp [split_apply,mul_ite]
  · simp only [liftFace, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.add_apply,bondAt,h01,h12,h20,hsp,if_false,mul_zero,false_and,add_zero]

/-- For unit isotropic exchanges, the physical bond acts by half of the
transposition minus one quarter of the identity. -/
theorem isotropic_swap (a b : A) (_hab : a ≠ b) (v : Word A → ℂ) (s : Word A) :
    (bondAt 1 1 1 a b *ᵥ v) s = v (s ∘ Equiv.swap a b)/2-v s/4 := by
  classical
  have eqs (t : Word A) : t=s ↔ agreeOff a b s t ∧ s a=t a ∧ s b=t b := by
    refine ⟨?_,?_⟩
    · rintro rfl; exact ⟨fun _ _ _ => rfl,rfl,rfl⟩
    · rintro ⟨h,ha,hb⟩
      funext i
      by_cases hia : i=a
      · subst i; exact ha.symm
      by_cases hib : i=b
      · subst i; exact hb.symm
      exact (h _ hia hib).symm
  have eqw (t : Word A) : t=s ∘ Equiv.swap a b ↔ agreeOff a b s t ∧ s b=t a ∧ s a=t b := by
    constructor
    · rintro rfl
      exact ⟨fun i ha hb => by simp [Equiv.swap_apply_of_ne_of_ne ha hb], by simp, by simp⟩
    · rintro ⟨h,ha,hb⟩
      funext i
      by_cases hia : i=a
      · subst i; simpa using ha.symm
      by_cases hib : i=b
      · subst i; simpa using hb.symm
      simpa [Equiv.swap_apply_of_ne_of_ne hia hib] using (h _ hia hib).symm
  have entry (t : Word A) : bondAt 1 1 1 a b s t =
      (if t=s ∘ Equiv.swap a b then (1/2:ℂ) else 0) - (if t=s then (1/4:ℂ) else 0) := by
    simp only [eqs,eqw,bondAt]
    by_cases he : agreeOff a b s t
    · simp only [he,if_true,true_and]
      cases s a <;> cases s b <;> cases t a <;> cases t b <;>
        norm_num [bond,sx,sy,sz] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
    · simp [he]
  simp [Matrix.mulVec, dotProduct,entry,sub_mul,Finset.sum_sub_distrib,ite_mul]
  ring

end Baxter.XYZ
