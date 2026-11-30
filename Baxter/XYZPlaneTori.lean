/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPlaneExchange
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Data.Int.ModEq

noncomputable section
open Filter
namespace Baxter.XYZ

def reducePlane (x y : ℕ) (u : Plane) : Cell x y :=
  (Int.castRingHom (ZMod x) (planeInteger u.1),Int.castRingHom (ZMod y) (planeInteger u.2))

theorem reduce_colour {x y : ℕ} (hx : 3∣x) (hy : 3∣y) (u : Plane) :
    triColour hx hy (reducePlane x y u)=planeColour u := by
  simp only [triColour,reducePlane,planeColour,map_sub,Int.coe_castRingHom,map_intCast]

theorem reduce_face (x y : ℕ) (u : Plane × Bool) (i : Fin 3) :
    reducePlane x y (triSites u i) = triSites (reducePlane x y u.1,u.2) i := by
  rcases u with ⟨⟨a,b⟩,s⟩
  have hp (n : ℕ) (t : ℤ) : ((t+1 : ℤ) : ZMod n)=(t : ZMod n)+1 := by simp only [Int.cast_add,Int.cast_one]
  have hm (n : ℕ) (t : ℤ) : ((t+ -1 : ℤ) : ZMod n)=(t : ZMod n)+ -1 := by simp only [Int.cast_add,Int.cast_neg,Int.cast_one]
  cases s <;> fin_cases i <;> simp [triSites,reducePlane,Matrix.cons_val,planeInteger]
  all_goals first | exact hp _ _ | exact hm _ _

def reduceSpin (x y : ℕ) {k : ℕ} (v : Plane × Fin k) := (reducePlane x y v.1,v.2)

private theorem small_cast {n : ℕ} {a b : ℤ} (hab : (b-a).natAbs<n)
    (h : Int.castRingHom (ZMod n) a=Int.castRingHom (ZMod n) b) : a=b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hab))).symm

/-- Every finite physical cylinder embeds without collisions in all sufficiently
large rectangular triangular tori when both periods tend independently to infinity. -/
theorem eventually_periodic_embedding {I : Type*} [Fintype I] {k : ℕ}
    (f : I ↪ (Plane × Fin k)) (x y : ℕ → ℕ) (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop) :
    ∀ᶠ n in atTop, Function.Injective ((reduceSpin (x n) (y n)) ∘ f) := by
  classical
  have H (i j : I) : ∀ᶠ n in atTop,
      reduceSpin (x n) (y n) (f i)=reduceSpin (x n) (y n) (f j) → i=j := by
    filter_upwards [hx.eventually_ge_atTop ((planeInteger (f j).1.1-planeInteger (f i).1.1).natAbs+1),
      hy.eventually_ge_atTop ((planeInteger (f j).1.2-planeInteger (f i).1.2).natAbs+1)] with n h₁ h₂ he
    apply f.injective
    refine Prod.ext (Prod.ext ?_ ?_) (congrArg (fun v : Cell (x n) (y n) × Fin k => v.2) he)
    · exact small_cast (a:=planeInteger (f i).1.1) (b:=planeInteger (f j).1.1) (n:=x n)
        (by omega) (congrArg (fun v : Cell (x n) (y n) × Fin k => v.1.1) he)
    · exact small_cast (a:=planeInteger (f i).1.2) (b:=planeInteger (f j).1.2) (n:=y n)
        (by omega) (congrArg (fun v : Cell (x n) (y n) × Fin k => v.1.2) he)
  exact (eventually_all.mpr (fun i => eventually_all.mpr (H i))).mono
    (fun _ h i j => h i j)

end Baxter.XYZ
