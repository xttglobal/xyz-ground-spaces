/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourSectors
import Mathlib.Data.List.OfFn

noncomputable section
namespace Baxter.XYZ.Honeycomb

abbrev CarryColour := Fin 3

/-- At one vertex the input colour and the auxiliary colour pass straight
through or exchange. Distinct incident colours are required. -/
def CarryStep (a u v b : CarryColour) : Prop :=
  a≠u ∧ ((u=v ∧ b=a) ∨ (v=a ∧ b=u))

inductive CarryPath : List CarryColour → List CarryColour → CarryColour → CarryColour → Prop
  | nil (a) : CarryPath [] [] a a
  | cons {u v a b c r s} (h : CarryStep a u v b) (p : CarryPath r s b c) :
      CarryPath (u::r) (v::s) a c

namespace CarryPath

theorem length {r s a b} (p : CarryPath r s a b) : r.length=s.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem append {r s t u a b c} (p : CarryPath r s a b) (q : CarryPath t u b c) :
    CarryPath (r++t) (s++u) a c := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem cut (r t : List CarryColour) {s a c} (p : CarryPath (r++t) s a c) :
    ∃ s₁ s₂ b,s=s₁++s₂ ∧ CarryPath r s₁ a b ∧ CarryPath t s₂ b c := by
  induction r generalizing s a with
  | nil => exact ⟨[],s,a,rfl,.nil a,p⟩
  | cons d r ih =>
    cases p with
    | cons h q =>
      obtain ⟨s₁,s₂,b,rfl,p₁,p₂⟩ := ih q
      exact ⟨_::s₁,s₂,b,rfl,.cons h p₁,p₂⟩

end CarryPath

private theorem extend_two (r : List CarryColour) (a b : CarryColour) (hab : a≠b) (c : CarryColour)
    (hc : c=a ∨ c=b ∨ c∈r) :
    ∃ v d, (d=a ∨ d=b) ∧ CarryPath r v d c := by
  induction r using List.reverseRecOn generalizing c with
  | nil =>
    simp only [List.not_mem_nil,or_false] at hc
    exact ⟨[],c,hc,.nil c⟩
  | append_singleton r t ih =>
    by_cases eq : c=t
    · subst c
      obtain ⟨g,hg,hne⟩ : ∃ g : CarryColour,(g=a ∨ g=b) ∧ g≠t := by
        by_cases h : a=t
        · exact ⟨b,Or.inr rfl,fun e => hab (h.trans e.symm)⟩
        · exact ⟨a,Or.inl rfl,h⟩
      obtain ⟨w,d,hd,p⟩ := ih g (hg.elim Or.inl (Or.inr ∘ Or.inl))
      exact ⟨w++[g],d,hd,p.append (.cons ⟨hne,Or.inr ⟨rfl,rfl⟩⟩ (.nil _))⟩
    · obtain ⟨w,d,hd,p⟩ := ih c (by simpa [eq] using hc)
      exact ⟨w++[t],d,hd,p.append (.cons ⟨eq,Or.inl ⟨rfl,rfl⟩⟩ (.nil _))⟩

private theorem swap_head (a b c d : CarryColour) (ha : a≠b) (hc : c≠a ∧ c≠b) (hd : d=a ∨ d=b) :
    ∃ w, CarryPath [a,b] w c d ∧ CarryPath [b,a] w c d := by
  rcases hd with rfl|rfl
  · exact ⟨[c,b],.cons ⟨hc.1,Or.inr ⟨rfl,rfl⟩⟩ (.cons ⟨ha,Or.inl ⟨rfl,rfl⟩⟩ (.nil _)),
      .cons ⟨hc.2,Or.inr ⟨rfl,rfl⟩⟩ (.cons ⟨ha.symm,Or.inr ⟨rfl,rfl⟩⟩ (.nil _))⟩
  · exact ⟨[c,a],.cons ⟨hc.1,Or.inr ⟨rfl,rfl⟩⟩ (.cons ⟨ha,Or.inr ⟨rfl,rfl⟩⟩ (.nil _)),
      .cons ⟨hc.2,Or.inr ⟨rfl,rfl⟩⟩ (.cons ⟨ha.symm,Or.inl ⟨rfl,rfl⟩⟩ (.nil _))⟩

theorem carry_self_successor (u : List CarryColour) : ∃ w c,CarryPath u w c c := by
  cases u with
  | nil => exact ⟨[],0,.nil 0⟩
  | cons a r =>
    obtain ⟨b,hb⟩ : ∃ b : CarryColour,b≠a := exists_ne a
    obtain ⟨w,d,h,p⟩ := extend_two r b a hb b (Or.inl rfl)
    rcases h with he|he
    · rw [he] at p
      exact ⟨a::w,b,.cons ⟨hb,Or.inl ⟨rfl,rfl⟩⟩ p⟩
    · rw [he] at p
      exact ⟨b::w,b,.cons ⟨hb,Or.inr ⟨rfl,rfl⟩⟩ p⟩

/-- An adjacent swap of distinct letters in a word containing every colour
has a common successor with the original word on the closed auxiliary loop. -/
theorem carry_swap_successor (r t : List CarryColour) (a b : CarryColour)
    (full : ∀ c : CarryColour,c∈r++a::b::t) :
    ∃ w d, CarryPath (r++a::b::t) w d d ∧ CarryPath (r++b::a::t) w d d := by
  by_cases h : a=b
  · subst b
    obtain ⟨w,d,p⟩ := carry_self_successor (r++a::a::t)
    exact ⟨w,d,p,p⟩
  have third : ∀ a b : CarryColour,a≠b → ∃ c : CarryColour,c≠a ∧ c≠b := by decide
  obtain ⟨c,ca,cb⟩ := third a b h
  have hc : c∈t++r := by
    have H := full c
    simp only [List.mem_append,List.mem_cons,ca,cb,false_or] at H ⊢
    exact H.symm
  obtain ⟨v,d,hd,p⟩ := extend_two (t++r) a b h c (Or.inr (Or.inr hc))
  obtain ⟨vt,vr,g,_,pt,pr⟩ := CarryPath.cut t r p
  obtain ⟨s,pa,pb⟩ := swap_head a b c d h ⟨ca,cb⟩ hd
  exact ⟨vr++(s++vt),g,pr.append (pa.append pt),pr.append (pb.append pt)⟩

end Baxter.XYZ.Honeycomb

