/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechExterior
import Mathlib.Order.Interval.Finset.Fin

/-! Complementary exterior signs in the wedge product of the physical
Koszul complex. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {k : ℕ}

def wedgeOrientation (s : Finset (Fin k)) : ℂ :=
  (∏ j ∈ s,(-1:ℂ)^j.val) * ∏ j ∈ Finset.range s.card,(-1:ℂ)^j

theorem wedgeOrientation_insert (s : Finset (Fin k)) (i : Fin k) (h : i∉s) :
    wedgeOrientation (insert i s)=wedgeOrientation s * ((-1:ℂ)^i.val*(-1:ℂ)^s.card) := by
  rw [wedgeOrientation,Finset.prod_insert h,Finset.card_insert_of_notMem h,Finset.prod_range_succ]
  unfold wedgeOrientation
  ring

private theorem sign_times_self (a : ℕ) : (-1:ℂ)^a*(-1:ℂ)^a=1 := by
  rw [←mul_pow]
  norm_num

/-- The two deletion orders from complementary exterior degrees carry
opposite signs. This is the horizontal Stokes sign. -/
theorem wedgeOrientation_delete (s : Finset (Fin k)) (i : Fin k) (hi : i∉s) :
    wedgeOrientation s * insertionSign s i +
      (-1:ℂ)^(s.card+1) * wedgeOrientation (insert i s) * insertionSign (insert i s)ᶜ i=0 := by
  let I := Finset.Iio i
  have e : s.filter (· < i)=I.filter (·∈s) := by ext a; simp [I,and_comm]
  have f : ((insert i s)ᶜ).filter (· < i)=I.filter (·∉s) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_compl,Finset.mem_insert,I,Finset.mem_Iio]
    constructor
    · rintro ⟨ha,lt⟩; exact ⟨lt,fun h => ha (Or.inr h)⟩
    · rintro ⟨lt,ha⟩; exact ⟨not_or.mpr ⟨lt.ne,ha⟩,lt⟩
  have n := Finset.card_filter_add_card_filter_not (s:=I) (fun j => j∈s)
  have sum : (I.filter (·∈s)).card+(I.filter (·∉s)).card=i.val := n.trans (Fin.card_Iio i)
  have equal : (-1:ℂ)^i.val = (-1:ℂ)^(I.filter (·∈s)).card*(-1:ℂ)^(I.filter (·∉s)).card := by
    rw [←pow_add,sum]
  rw [wedgeOrientation_insert _ _ hi,insertionSign,insertionSign,e,f,equal,pow_succ]
  linear_combination (norm := ring_nf) -wedgeOrientation s*(-1:ℂ)^(I.filter (·∈s)).card *
    ((-1:ℂ)^(I.filter (·∉s)).card)^2 * (sign_times_self s.card) -
    wedgeOrientation s*(-1:ℂ)^(I.filter (·∈s)).card * (sign_times_self (I.filter (·∉s)).card)

end Baxter.XYZ.Cech
