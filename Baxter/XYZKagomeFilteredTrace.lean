/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeConeDual

/-! Exactness of a finite triangular mapping cone, allowing the
summand spaces and the diagonal differentials to depend on a subset. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {ι : Type} [Fintype ι]
variable (C : Finset ι → SquareZero)

abbrev ExteriorFamily := (s : Finset ι) → (C s).V

/-- The mapping cone of a pairing with acyclic diagonal mapping cones
is acyclic when the remaining physical rows decrease subset cardinality. -/
theorem triangular_exact (D : ExteriorFamily C →ₗ[ℂ] ExteriorFamily C) (sq : ∀ a,D (D a)=0)
    (localExact : ∀ (s : Finset ι) (v : (C s).V),(C s).d v=0 → ∃ b,(C s).d b=v)
    (triangular : ∀ (a : ExteriorFamily C) (s : Finset ι),
      (∀ t,s.card<t.card → a t=0) → D a s=(C s).d (a s))
    (a : ExteriorFamily C) (ha : D a=0) : ∃ b,D b=a := by
  classical
  have step (q : ℕ) : ∀ a : ExteriorFamily C,D a=0 → (∀ t,q≤t.card → a t=0) → ∃ b,D b=a := by
    induction q with
    | zero =>
      intro v _ hv
      exact ⟨0,(map_zero D).trans (funext (fun t => (hv t (Nat.zero_le _)).symm))⟩
    | succ q ih =>
      intro v hv bound
      have diag (s : Finset ι) (hs : s.card=q) : ∃ b,(C s).d b=v s := by
        apply localExact s
        have H := triangular v s (fun t ht => bound t (by omega))
        rw [hv] at H
        exact H.symm
      let lifting (s : Finset ι) := if h : s.card=q then (diag s h).choose else 0
      have hl (s : Finset ι) (hs : q≤s.card) : D lifting s=v s := by
        rw [triangular _ s (fun t ht => by dsimp only [lifting]; exact dif_neg (by omega))]
        by_cases eq : s.card=q
        · change (C s).d (if h : s.card=q then _ else _)=_
          rw [dif_pos eq]
          exact (diag s eq).choose_spec
        · rw [show lifting s=0 from dif_neg eq,map_zero,bound s (by omega)]
      obtain ⟨w,hw⟩ := ih (v-D lifting) (by rw [map_sub,hv,sq,sub_self]) (fun t ht => by
        change v t-D lifting t=0; rw [hl t ht,sub_self])
      exact ⟨w+lifting,by rw [map_add,hw,sub_add_cancel]⟩
  exact step (Fintype.card ι+1) a ha (fun s hs => (by have := Finset.card_le_univ s; omega : False).elim)

end Baxter.XYZ.Cech
