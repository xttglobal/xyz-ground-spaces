/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingStrip

noncomputable section
namespace Baxter.XYZ.Honeycomb

abbrev CrystalFibre {k y : ℕ} (s : ZMod y → Fin 3) :=
  {c : BasedColouring (3*k) y (phaseWord k 0) // sideSeam c.val=s}

def slabHeight {k y : ℕ} {s : ZMod y → Fin 3} (pieces : ℕ → CrystalFibre (k:=k) s) (i j : ℕ) : Fin 4 :=
  liftHeight (pieces (i/(3*k))).val.val (i%(3*k)) j

theorem slab_entry {k y : ℕ} (hk : 0<k) {s : ZMod y → Fin 3} (pieces : ℕ → CrystalFibre (k:=k) s)
    (t u j : ℕ) (hu : u≤3*k) :
    slabHeight pieces (u+(3*k)*t) j=liftHeight (pieces t).val.val u j := by
  have w : 0<3*k := by omega
  by_cases hi : u<3*k
  · simp [slabHeight,Nat.add_mul_div_left _ _ w,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]
  · have he : u=3*k := by omega
    subst u
    rw [lift_right,slabHeight]
    have modzero : (3*k+3*k*t)%(3*k)=0 := by simp
    rw [modzero,lift_left,lift_left,(pieces t).property,(pieces _).property]

theorem slab_proper {k y : ℕ} (hk : 0<k) {s : ZMod y → Fin 3} (pieces : ℕ → CrystalFibre (k:=k) s)
    (i j : ℕ) : Function.Injective ![slabHeight pieces i j,slabHeight pieces (i+1) j,slabHeight pieces i (j+1)] ∧
      Function.Injective ![slabHeight pieces (i+1) (j+1),slabHeight pieces (i+1) j,slabHeight pieces i (j+1)] := by
  let w := 3*k
  let t := i/w
  let u := i%w
  have hu : u<w := Nat.mod_lt _ (by dsimp [w]; omega)
  have he : i=u+w*t := (Nat.mod_add_div _ _).symm
  have a (j : ℕ) : slabHeight pieces i j=liftHeight (pieces t).val.val u j := he ▸ slab_entry hk pieces t u j hu.le
  have b (j : ℕ) : slabHeight pieces (i+1) j=liftHeight (pieces t).val.val (u+1) j := by
    rw [show i+1=(u+1)+w*t by omega]
    exact slab_entry hk pieces t (u+1) j (by omega)
  rw [a,b,a,b]
  exact lift_square_proper _ u j

theorem slab_row {k y : ℕ} {s : ZMod y → Fin 3} (pieces : ℕ → CrystalFibre (k:=k) s)
    (i j : ℕ) (hj : (j:ZMod y)=0) :
    slabHeight pieces i j=heightTranslate (seamHeight s j) (shortPhase i) := by
  rw [slabHeight,height_row _ _ _ hj,lift_left,(pieces _).property]
  congr 1
  apply Fin.ext
  change (i%(3*k))%3=i%3
  exact Nat.mod_mod_of_dvd i (dvd_mul_right 3 k)

theorem slab_detect {k y m : ℕ} [NeZero (3*k)] [NeZero y] (hk : 0<k) (hm : 0<m)
    {s : ZMod y → Fin 3} (f g : Fin m → CrystalFibre (k:=k) s)
    (h : ∀ i≤m*(3*k),∀ j≤y,
      slabHeight (fun n => f ⟨n%m,Nat.mod_lt _ hm⟩) i j=slabHeight (fun n => g ⟨n%m,Nat.mod_lt _ hm⟩) i j) :
    f=g := by
  funext t
  apply Subtype.ext
  apply Subtype.ext
  apply lift_rectangle_injective
  intro i hi j hj
  have hu : i+(3*k)*t.val≤m*(3*k) := by
    have M := Nat.mul_le_mul_left (3*k) (show t.val+1≤m from t.isLt)
    rw [Nat.mul_add] at M
    rw [Nat.mul_comm m]
    omega
  have eq := h (i+(3*k)*t.val) hu j hj
  rw [slab_entry hk _ _ _ _ hi,slab_entry hk _ _ _ _ hi] at eq
  simpa only [Nat.mod_eq_of_lt t.isLt] using eq

end Baxter.XYZ.Honeycomb

