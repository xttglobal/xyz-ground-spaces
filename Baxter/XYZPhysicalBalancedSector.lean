/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBalancedSpectrum

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

def zrow {x : ℕ} [NeZero x] (v : Fin x → Fin 3) : BoundaryRow x :=
  v ∘ (ZMod.finEquiv x).symm

theorem zrow_count {x : ℕ} [NeZero x] (v : Fin x → Fin 3) (d : Fin 3) :
    rowMultiplicity (zrow v) d=wordCount v d :=
  Equiv.sum_comp (ZMod.finEquiv x).symm.toEquiv (fun i => if v i=d then 1 else 0)

/-- Physical transfer on the ordered vertices of a finite strip. Each
integer entry counts legal honeycomb row fillings with these boundary edges. -/
def physicalTransfer (x : ℕ) [NeZero x] : Matrix (Fin x → Fin 3) (Fin x → Fin 3) ℂ :=
  Matrix.of fun v w => (colourTransfer x (zrow v) (zrow w):ℂ)

private def rowSign {x : ℕ} [NeZero x] (v : Fin x → Fin 3) : ℂ :=
  signValue (inversionParity (boundaryWord (zrow v)))

private theorem rowSign_sq {x : ℕ} [NeZero x] (v : Fin x → Fin 3) : rowSign v*rowSign v=1 := by
  unfold rowSign signValue
  split_ifs <;> norm_num

private theorem signed_even {x : ℕ} [NeZero x] (v w : Fin x → Fin 3)
    (ev : ∀ a,Even (wordCount v a)) :
    physicalTransfer x v w=rowSign v*rowSign w*complexTransfer x v w := by
  have twist (a : Fin 3) : signValue (boundaryTwist (zrow v) a)=1 := by
    obtain ⟨k,hk⟩ := ev a
    unfold boundaryTwist
    rw [boundary_occupation,zrow_count,hk,Nat.cast_add]
    simp [signValue,show ∀ t : ZMod 2,t+t=0 by decide]
  have E := physical_transfer_signed x (zrow v) (zrow w)
  rw [transfer_monodromy] at E
  simp only [twist,one_mul] at E
  have M (a : Fin 3) : colourMonodromy x (zrow v) (zrow w) a a=
      (List.ofFn fun i => colourVertex (v i) (w i)).prod a a := by
    simp [colourMonodromy,zrow]
  simp only [M] at E
  change (colourTransfer x (zrow v) (zrow w):ℂ)=
    (signValue (inversionParity (boundaryWord (zrow v))):ℂ)*
    (signValue (inversionParity (boundaryWord (zrow w))):ℂ)*
    ((∑ a : Fin 3,(List.ofFn fun i => colourVertex (v i) (w i)).prod a a :ℤ):ℂ)
  exact_mod_cast E

private theorem untwisted_zero {x : ℕ} (v w : Fin x → Fin 3) (d : Fin 3)
    (h : wordCount v d≠wordCount w d) : complexTransfer x v w=0 := by
  let T := complexTransfer x
  have e := congrArg (fun A : Matrix (Fin x → Fin 3) (Fin x → Fin 3) ℂ => A v w)
    (transfer_commutes_recolour x d d)
  have pop (u : Fin x → Fin 3) : (∑ i, if u i=d then (1:ℂ) else 0)=(wordCount u d:ℂ) := by
    simp [wordCount]
  rw [recolour_diagonal] at e
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,pop] at e
  have bad : (wordCount v d:ℂ)≠wordCount w d := by exact_mod_cast h
  exact (mul_eq_zero.mp (show complexTransfer x v w*((wordCount v d:ℂ)-wordCount w d)=0 by
    linear_combination -e)).resolve_right (sub_ne_zero.mpr bad)

/-- Conjugating an even-sector wave function by its inversion signs
intertwines the nonnegative strip transfer and the untwisted one. -/
theorem physical_even_intertwines {x : ℕ} [NeZero x] (p : Fin 3 → ℕ) (ep : ∀ d,Even (p d))
    (v : (Fin x → Fin 3) → ℂ) (weights : ∀ w,v w≠0 → ∀ d,wordCount w d=p d)
    (s : Fin x → Fin 3) :
    (complexTransfer x *ᵥ (fun t => rowSign t*v t)) s=rowSign s*(physicalTransfer x *ᵥ v) s := by
  change (∑ t,complexTransfer x s t*(rowSign t*v t))=rowSign s*∑ t,physicalTransfer x s t*v t
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : v t=0
  · simp [ht]
  by_cases hs : ∀ d,wordCount s d=p d
  · rw [signed_even s t (fun d => hs d ▸ ep d)]
    linear_combination -(rowSign t*complexTransfer x s t*v t)*rowSign_sq s
  · obtain ⟨d,hd⟩ := not_forall.mp hs
    have H : wordCount s d≠wordCount t d := (weights t ht d).symm ▸ hd
    have z := transfer_sector_zero (zrow s) (zrow t) d (by simpa only [zrow_count] using H)
    simp [untwisted_zero s t d H,physicalTransfer,z]

/-- Every physical eigenvalue carried by an even sector of a strip
of width 6n occurs in the physical sector with 2n edges of each colour. -/
theorem physical_balanced_eigenvalue (n : ℕ) [NeZero (3*(2*n))] (value : ℂ) (p : Fin 3 → ℕ)
    (ep : ∀ d,Even (p d)) (pop : (∑ d,p d)=3*(2*n))
    (v : (Fin (3*(2*n)) → Fin 3) → ℂ) (hv : v≠0)
    (he : physicalTransfer (3*(2*n)) *ᵥ v=value • v)
    (hw : ∀ w,v w≠0 → ∀ d,wordCount w d=p d) :
    ∃ u : (Fin (3*(2*n)) → Fin 3) → ℂ,u≠0 ∧ physicalTransfer (3*(2*n)) *ᵥ u=value • u ∧
      ∀ w,u w≠0 → ∀ d,wordCount w d=2*n := by
  classical
  let flip (u : (Fin (3*(2*n)) → Fin 3) → ℂ) (s) := rowSign s*u s
  have invol (u) : flip (flip u)=u := by funext s; simp only [flip,←mul_assoc,rowSign_sq,one_mul]
  have nz (u) (h : u≠0) : flip u≠0 := by
    intro e
    apply h
    rw [←invol u,e]
    funext w
    simp [flip]
  have support (u) (w) (h : flip u w≠0) : u w≠0 := by intro e; exact h (by simp [flip,e])
  have E : complexTransfer (3*(2*n)) *ᵥ flip v=value • flip v := by
    funext w
    rw [show (complexTransfer (3*(2*n)) *ᵥ flip v) w=_ from physical_even_intertwines p ep v hw w,he]
    simp [flip,mul_left_comm]
  obtain ⟨u,hu,eu,su⟩ := balanced_sector_eigenvalue (2*n) value p pop (flip v) (nz v hv) E
    (fun w h => hw w (support v w h))
  refine ⟨flip u,nz u hu,?_,fun w h => su w (support u w h)⟩
  funext w
  have h := physical_even_intertwines (fun _ => 2*n) (fun _ => ⟨n,by omega⟩) (flip u)
    (fun t h => su t (support u t h)) w
  change (complexTransfer (3*(2*n)) *ᵥ flip (flip u)) w=_ at h
  rw [invol,eu] at h
  change (physicalTransfer (3*(2*n)) *ᵥ flip u) w=value*(rowSign w*u w)
  change value*u w=rowSign w*(physicalTransfer (3*(2*n)) *ᵥ flip u) w at h
  linear_combination -rowSign w*h-(physicalTransfer (3*(2*n)) *ᵥ flip u) w*rowSign_sq w

end Baxter.XYZ.Honeycomb
