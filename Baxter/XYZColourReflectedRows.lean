/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourTransfer
import Mathlib.LinearAlgebra.Matrix.Permutation

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

private def shifted {x : ℕ} (v : BoundaryRow x) (i : ZMod x) := v (i+1)

private def shiftEquiv (x : ℕ) : Equiv.Perm (BoundaryRow x) where
  toFun := shifted
  invFun := fun v i => v (i-1)
  left_inv v := by funext i; simp [shifted]
  right_inv v := by funext i; simp [shifted]

private theorem swap_letters : ∀ a b c : Fin 3,
    Function.Injective ![a,b,c] → Function.Injective ![b,a,c] := by decide

private def reflected {x : ℕ} (v w : BoundaryRow x) : RowFilling v w ≃ RowFilling w (shifted v) where
  toFun p := ⟨(fun i => p.val.2 (i+1),p.val.1),fun i =>
    ⟨swap_letters _ _ _ (p.property i).2,swap_letters _ _ _ (p.property (i+1)).1⟩⟩
  invFun p := ⟨(p.val.2,fun i => p.val.1 (i-1)),fun i => ⟨by
    have h := swap_letters _ _ _ (p.property (i-1)).2
    simpa [shifted] using h,by simpa using swap_letters _ _ _ (p.property i).1⟩⟩
  left_inv p := by
    apply Subtype.ext
    change (p.val.1,fun i => p.val.2 (i-1+1))=p.val
    simp
  right_inv p := by
    apply Subtype.ext
    change ((fun i => p.val.1 (i+1-1)),p.val.2)=p.val
    simp

/-- A half-turn through a filled row exchanges its cuts with a unit
horizontal translation of the initial word. -/
theorem reflected_transfer (x : ℕ) [NeZero x] (v w : BoundaryRow x) :
    colourTransfer x v w=colourTransfer x w (fun i => v (i+1)) :=
  Nat.card_congr (reflected v w)

private theorem shift_power (x : ℕ) [NeZero x] : (shiftEquiv x)^x=1 := by
  have e (n : ℕ) (v : BoundaryRow x) (i : ZMod x) :
      ((shiftEquiv x)^n) v i=v (i+(n:ZMod x)) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      change ((shiftEquiv x)^n) v (i+1)=_
      rw [ih,Nat.cast_succ]; congr 1; abel
  ext v i
  simp [e]

/-- For height 2x, taking the physical transfer to the full height is
exactly the x-th power of its nonnegative symmetric Gram matrix. -/
theorem reflected_transfer_power (x : ℕ) [NeZero x] :
    (colourTransfer x)^(2*x)=(colourTransfer x*(colourTransfer x)ᵀ)^x := by
  classical
  let T := colourTransfer x
  let P := ((shiftEquiv x)⁻¹).permMatrix ℕ
  have L : P*T=Tᵀ := by
    rw [show P*T=T.submatrix (shiftEquiv x).symm id from PEquiv.toMatrix_toPEquiv_mul _ _]
    ext v w
    have h := reflected_transfer x ((shiftEquiv x).symm v) w
    change T ((shiftEquiv x).symm v) w=T w ((shiftEquiv x) ((shiftEquiv x).symm v)) at h
    change T ((shiftEquiv x).symm v) w=T w v
    simpa only [Equiv.apply_symm_apply] using h
  have R : T*P=Tᵀ := by
    rw [show T*P=T.submatrix id (shiftEquiv x) from PEquiv.mul_toMatrix_toPEquiv _ _]
    ext v w
    exact (reflected_transfer x w v).symm
  have p : P^x=1 := by
    change (Matrix.permMatrixHom (R:=ℕ) (shiftEquiv x))^x=1
    rw [←map_pow,shift_power,map_one]
  have comm : Commute T P := R.trans L.symm
  change T^(2*x)=(T*Tᵀ)^x
  rw [←R,←Matrix.mul_assoc,←pow_two,(comm.pow_left 2).mul_pow,p,mul_one,pow_mul]

end Baxter.XYZ.Honeycomb
