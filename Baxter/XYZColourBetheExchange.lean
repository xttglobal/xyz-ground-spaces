/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheVacuum

/-! The three exchange relations of the nested algebraic Bethe ansatz,
derived from the physical trigonometric monodromy. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

abbrev diagonal (s u : K) := entry s u 0 0
abbrev create (s u : K) (a : Fin 2) := entry s u 0 a.succ
abbrev lower (s u : K) (a b : Fin 2) := entry s u a.succ b.succ

theorem diagonal_create (s u v : K) (hu : u≠0) (b : Fin 2) :
    distinctWeight s (v/u) • (diagonal s u*create s v b)=
    equalWeight s (v/u) • (create s v b*diagonal s u)-
      exchange s (v/u) 0 b.succ • (create s u b*diagonal s v) := by
  have H := entry_RTT s (v/u) u 0 0 b.succ 0
  rw [div_mul_cancel₀ v hu] at H
  rw [show straight s (v/u) 0 0=equalWeight s (v/u) from if_pos rfl,
    show exchange s (v/u) 0 0=0 from if_pos rfl,zero_smul,add_zero,
    show straight s (v/u) b.succ 0=distinctWeight s (v/u) from if_neg (Fin.succ_ne_zero _)] at H
  exact eq_sub_of_add_eq H.symm

theorem lower_create (s u v : K) (hv : v≠0) (a b c : Fin 2) :
    distinctWeight s (u/v) • (lower s u a b*create s v c)=
      straight s (u/v) b.succ c.succ • (create s v c*lower s u a b)+
      exchange s (u/v) c.succ b.succ • (create s v b*lower s u a c)-
      exchange s (u/v) a.succ 0 • (create s u b*lower s v a c) := by
  have H := entry_RTT s (u/v) v a.succ 0 b.succ c.succ
  rw [div_mul_cancel₀ u hv] at H
  change (if a.succ=0 then _ else distinctWeight s (u/v)) • _+_=_ at H
  rw [if_neg (Fin.succ_ne_zero _)] at H
  exact eq_sub_of_add_eq H

theorem create_exchange (s u v : K) (hv : v≠0) (a b : Fin 2) :
    equalWeight s (u/v) • (create s u a*create s v b)=
      straight s (u/v) a.succ b.succ • (create s v b*create s u a)+
      exchange s (u/v) b.succ a.succ • (create s v a*create s u b) := by
  have H := entry_RTT s (u/v) v 0 0 a.succ b.succ
  rw [div_mul_cancel₀ u hv] at H
  change equalWeight s (u/v) • _+(if (0:Fin 3)=0 then (0:K) else _) • _=_ at H
  rwa [if_pos rfl,zero_smul,add_zero] at H

end Baxter.XYZ.Honeycomb.Bethe
