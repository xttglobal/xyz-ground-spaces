/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechOccupation

noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ} [NeZero x] [NeZero y]
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

def holeProfile (h v : Cell x y × Bool) : ℕ :=
  if v=h then 0 else if v.2=h.2 then 2 else 1

omit [NeZero x] [NeZero y] in
theorem missing_profile_iff (S : Finset (Fin k)) :
    missingSubset index S ↔ ∃ h : Cell x y × Bool, ∀ v,
      (vertexOccupation index S v).val = holeProfile h v := by
  constructor
  · rintro ⟨t,u,h₀,h₂,h₁⟩
    refine ⟨(u,t),?_⟩
    rintro ⟨v,s⟩
    by_cases hs : s=t
    · subst s
      by_cases hv : v=u
      · subst v; simpa [holeProfile,sideOccupation] using congrArg Fin.val h₀
      · simpa [holeProfile,hv,sideOccupation] using congrArg Fin.val (h₂ v hv)
    · have hst : s = !t := by cases s <;> cases t <;> simp_all
      have H := congrArg Fin.val (h₁ v)
      change (vertexOccupation index S (v,!t)).val = 1 at H
      simp only [holeProfile,Prod.mk.injEq,hs,and_false,if_false]
      simpa only [hst] using H
  · rintro ⟨⟨u,t⟩,h⟩
    refine ⟨t,u,Fin.ext ?_,fun v hv => Fin.ext ?_,fun v => Fin.ext ?_⟩
    · simpa [holeProfile,sideOccupation] using h (u,t)
    · simpa [holeProfile,hv,sideOccupation] using h (v,t)
    · have H := h (v,!t)
      cases t <;> simpa [holeProfile,sideOccupation] using H

omit [NeZero x] [NeZero y] in
/-- With a fixed hole left untouched in the source, all mixed one-removal
targets have the same hole. Therefore only the two parities of the chosen
doubled face can occur as nonzero mixed targets. -/
theorem same_face_of_missing_removals (S T : Finset (Fin k))
    (a b : Fin k) (ha : a ∉ S) (hb : b ∉ T) (he : insert a S = insert b T)
    (d : Cell x y × Bool) (hd : ∀ v, (vertexOccupation index S v).val = holeProfile d v)
    (had : (index a).1 ≠ d) (hT : missingSubset index T) : (index a).1 = (index b).1 := by
  obtain ⟨c,hc⟩ := (missing_profile_iff index T).mp hT
  have H (v : Cell x y × Bool) : holeProfile d v + (if (index a).1=v then 1 else 0) =
      holeProfile c v + (if (index b).1=v then 1 else 0) := by
    rw [←hd,←hc,←occupation_insert index S a ha,he,occupation_insert index T b hb]
  have hec : d=c := by
    have h₀ := H d
    by_contra hn
    simp [holeProfile,had,hn] at h₀
    split_ifs at h₀ <;> omega
  subst c
  by_contra hn
  have h₀ := H (index a).1
  simp [Ne.symm hn] at h₀

def doubleProfile (d v : Cell x y × Bool) : ℕ := if v.2 ≠ d.2 ∨ v=d then 2 else 1

omit [NeZero x] [NeZero y] in
theorem doubled_profile_iff (S : Finset (Fin k)) :
    doubledSubset index S ↔ ∃ d : Cell x y × Bool, ∀ v,
      (vertexOccupation index S v).val = doubleProfile d v := by
  constructor
  · rintro ⟨t,u,h₂,h₁,hfull⟩
    refine ⟨(u,t),?_⟩
    rintro ⟨w,s⟩
    by_cases he : s=t
    · subst s
      by_cases hw : w=u
      · subst w; simpa [doubleProfile,sideOccupation] using congrArg Fin.val h₂
      · simpa [doubleProfile,hw,sideOccupation] using congrArg Fin.val (h₁ w hw)
    · have hs : s = !t := by cases s <;> cases t <;> simp_all
      have H := congrArg Fin.val (hfull w)
      change (vertexOccupation index S (w,!t)).val = 2 at H
      simpa [doubleProfile,he,←hs] using H
  · rintro ⟨⟨u,t⟩,h⟩
    refine ⟨t,u,Fin.ext ?_,fun w hw => Fin.ext ?_,fun w => Fin.ext ?_⟩
    · simpa [doubleProfile,sideOccupation] using h (u,t)
    · simpa [doubleProfile,hw,sideOccupation] using h (w,t)
    · have H := h (w,!t)
      cases t <;> simpa [doubleProfile,sideOccupation] using H

/-- Two holes in the single sublattice of a double-double term identify
its two one-double removals. The other colours and sites cannot contribute. -/
theorem double_removals (hx : 2 ≤ x) (hy : 2 ≤ y) (S U : Finset (Fin k))
    (a j : Fin k) (ha : a∉S) (hj : j∉U) (he : insert a S = insert j U)
    (d g : Cell x y × Bool) (hd : ∀ v, (vertexOccupation index S v).val = doubleProfile d v)
    (hg : ∀ v, (vertexOccupation index U v).val = doubleProfile g v)
    (hs : (index a).1.2 = d.2) (hne : (index a).1 ≠ d) :
    (g = d ∧ (index j).1=(index a).1) ∨ (g=(index a).1 ∧ (index j).1=d) := by
  have h (v : Cell x y × Bool) :
      doubleProfile d v + (if (index a).1=v then 1 else 0) =
      doubleProfile g v + (if (index j).1=v then 1 else 0) := by
    rw [←hd,←hg,←occupation_insert index S a ha,he,occupation_insert index U j hj]
  have gside : g.2=d.2 := by
    by_contra hn
    obtain ⟨t,htd,hta⟩ := outside_pair hx hy d.1 (index a).1.1
    have hvd : (t,d.2) ≠ d := fun he => htd (congrArg Prod.fst he)
    have hva : (index a).1 ≠ (t,d.2) := fun he => hta (congrArg Prod.fst he).symm
    have hh := h (t,d.2)
    simp [doubleProfile,hvd,hva,Ne.symm hn] at hh
    split_ifs at hh <;> omega
  have which : g=d ∨ g=(index a).1 := by
    by_contra! hn
    have hh := h g
    simp [doubleProfile,gside,hn.1,Ne.symm hn.2] at hh
    split_ifs at hh <;> omega
  rcases which with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    by_contra hn
    have hh := h (index a).1
    simp [hn] at hh
  · right
    refine ⟨rfl,?_⟩
    by_contra hn
    have hh := h d
    simp [doubleProfile,hs,Ne.symm hne,hne,hn] at hh

abbrev doubleAt (S : Finset (Fin k)) (d : Cell x y × Bool) :=
  ∀ v, (vertexOccupation index S v).val = doubleProfile d v

include e in
theorem doubleAt_card (S : Finset (Fin k)) (d : Cell x y × Bool) (hd : doubleAt index S d) :
    S.card=n+1 := by
  rcases d with ⟨u,_|_⟩
  · have hfull (v) : (sideOccupation index S true v).val=2 := by simpa [doubleProfile,sideOccupation] using hd (v,true)
    have hexc : sideOccupation index S false u=2 := Fin.ext (by simpa [doubleProfile,sideOccupation] using hd (u,false))
    have hsingle (v) (hv : v≠u) : sideOccupation index S false v=1 :=
      Fin.ext (by simpa [doubleProfile,hv,sideOccupation] using hd (v,false))
    have a := sum_one_exception (sideOccupation index S false) u 1 hsingle
    have b := degree_subset index S
    simp [exteriorDegree,hfull,Fintype.card_prod,ZMod.card] at b
    rw [hexc] at a
    change (∑ v,(sideOccupation index S false v).val) + 1 = (x*y)*1+2 at a
    rw [spin_count e]
    omega
  · have hfull (v) : (sideOccupation index S false v).val=2 := by simpa [doubleProfile,sideOccupation] using hd (v,false)
    have hexc : sideOccupation index S true u=2 := Fin.ext (by simpa [doubleProfile,sideOccupation] using hd (u,true))
    have hsingle (v) (hv : v≠u) : sideOccupation index S true v=1 :=
      Fin.ext (by simpa [doubleProfile,hv,sideOccupation] using hd (v,true))
    have a := sum_one_exception (sideOccupation index S true) u 1 hsingle
    have b := degree_subset index S
    simp [exteriorDegree,hfull,Fintype.card_prod,ZMod.card] at b
    rw [hexc] at a
    change (∑ v,(sideOccupation index S true v).val) + 1 = (x*y)*1+2 at a
    rw [spin_count e]
    omega

theorem doubleAt_unique (hx : 2 ≤ x) (hy : 2 ≤ y) (S : Finset (Fin k))
    (d g : Cell x y × Bool) (hd : doubleAt index S d) (hg : doubleAt index S g) : d=g := by
  have hh (v) := (hd v).symm.trans (hg v)
  have hs : d.2=g.2 := by
    by_contra hn
    obtain ⟨u,hu,_⟩ := outside_pair hx hy d.1 d.1
    have ne : (u,d.2) ≠ d := fun h => hu (congrArg Prod.fst h)
    simpa [doubleProfile,hn,ne] using hh (u,d.2)
  by_contra hn
  simpa [doubleProfile,hs,hn] using hh d

def singleSide (t : Bool) (w : Cell x y × Bool) : ℕ := if w.2=t then 1 else 2

omit [NeZero x] [NeZero y] in
theorem double_contains (S : Finset (Fin k)) (d : Cell x y × Bool)
    (hd : doubleAt index S d) (p : Bool) : index.symm (d,p) ∈ S := by
  have h := hd d
  simp only [doubleProfile,ne_eq,not_true_eq_false,or_true,if_true,vertexOccupation,Fintype.sum_bool] at h
  cases p <;> by_contra hn <;> simp [hn] at h <;> split_ifs at h <;> omega

omit [NeZero x] [NeZero y] in
theorem removal_single_side (S : Finset (Fin k)) (d : Cell x y × Bool)
    (hd : doubleAt index S d) (p : Bool) (v : Cell x y × Bool) :
    (vertexOccupation index (S.erase (index.symm (d,p))) v).val = singleSide d.2 v := by
  let i := index.symm (d,p)
  have hi : i∈S := double_contains index S d hd p
  have he := occupation_insert index (S.erase i) i (by simp) v
  rw [Finset.insert_erase hi,hd] at he
  change _ = singleSide d.2 v
  by_cases hv : d=v
  · subst v; simp [i,doubleProfile,singleSide] at he ⊢; omega
  · simpa [i,doubleProfile,singleSide,hv,Ne.symm hv,eq_comm] using he.symm

/-- At a fixed-centre pivot residual each uniform target sees only
the one missing parity at its own centre of the appropriate colour. -/
theorem only_centre_preimage (hx : 2 ≤ x) (hy : 2 ≤ y) (U : Finset (Fin k)) (t : Bool)
    (hu : ∀ v, (vertexOccupation index U v).val=singleSide t v)
    (i j : Fin k) (hi : i∉U) (hj : j∉U) (hif : (index i).1=(0,t))
    (hT : ∃ s, doubleAt index (insert j U) (0,s)) : i=j := by
  obtain ⟨s,hs⟩ := hT
  have h (v : Cell x y × Bool) : singleSide t v + (if (index j).1=v then 1 else 0) =
      doubleProfile (0,s) v := by rw [←hu,←occupation_insert index U j hj,hs]
  obtain ⟨a,ha,hj'⟩ := outside_pair hx hy (0 : Cell x y) (index j).1.1
  have hne : (index j).1 ≠ (a,t) := fun he => hj' (congrArg Prod.fst he).symm
  have hts : t=s := by
    by_contra hn
    simpa [singleSide,doubleProfile,hne,hn,ha] using h (a,t)
  subst s
  have hjf : (index j).1=(0,t) := by
    by_contra hn
    simpa [singleSide,doubleProfile,hn] using h (0,t)
  have h₁ : vertexOccupation index U (0,t)=1 := Fin.ext (by simpa [singleSide] using hu (0,t))
  obtain ⟨p,hp,_⟩ := occupation_one index U _ h₁
  have ne_i : (index i).2 ≠ p := by
    intro he
    have E : index i = ((0,t),p) := Prod.ext hif he
    exact hi (by simpa [←E] using hp)
  have ne_j : (index j).2 ≠ p := by
    intro he
    have E : index j = ((0,t),p) := Prod.ext hjf he
    exact hj (by simpa [←E] using hp)
  apply index.injective
  apply Prod.ext (hif.trans hjf.symm)
  cases a : (index i).2 <;> cases b : (index j).2 <;> cases p <;> simp_all

end Baxter.XYZ.Cech
