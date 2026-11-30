/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheAuxContract
import Baxter.XYZColourBetheMarkedTransport

/-! The wanted residue and every on-shell simple-root residue of the
three-colour transfer, expressed through its nested contraction. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

def wantedProduct (s u : K) (vs : List K) := (vs.map (fun v => equalWeight s (v/u)/distinctWeight s (v/u))).prod

private theorem wanted_eq (s u : K) (xs : Rapidities K) : wantedA s u xs=wantedProduct s u (xs.map Prod.fst) := by
  simp [wantedA,wantedProduct,List.map_map,Function.comp_def]

theorem tensorWord_congr (s : K) (n : ℕ) (vs : List K) (F G : List (Fin 2) → K)
    (h : ∀ ds,ds.length=vs.length → F ds=G ds) : tensorWord s n vs F=tensorWord s n vs G := by
  apply overColours_congr
  intro xs e
  have len := congrArg List.length e
  rw [h _ (by simpa only [colourWord,List.length_map] using len)]

private theorem tensor_sum_two (s : K) (n : ℕ) (vs : List K) (F : Fin 2 → List (Fin 2) → K) :
    (∑ a : Fin 2,tensorWord s n vs (F a))=tensorWord s n vs (fun ds => ∑ a : Fin 2,F a ds) := by
  simp only [Fin.sum_univ_two,tensorWord_add]

omit [Field K] in
private theorem clean_of_names {u : K} {vs : List K} {xs : Rapidities K} (hn : u∉vs)
    (h : xs.map Prod.fst=vs) : clean u xs := by
  intro p hp he
  exact hn (h ▸ he ▸ List.mem_map_of_mem hp)

theorem marked_wanted (s : K) (n : ℕ) (u : K) (vs : List K) (F : List (Fin 2) → K)
    (hn : u∉vs) (C : K) (aux : ∀ ds,ds.length=vs.length → auxTransfer s u vs F ds=C*F ds) :
    markedRow s n u (mark u) vs F=
      (equalWeight s u^n*wantedProduct s u vs+distinctWeight s u^n*C) • tensorWord s n vs F := by
  have A : collect vs F (fun xs => orderA s n (mark u) u xs)=
      (equalWeight s u^n*wantedProduct s u vs) • tensorWord s n vs F := by
    rw [collect_congr vs F _ (fun xs => (equalWeight s u^n*wantedProduct s u vs) • creationWord s n xs)
      (fun xs h => by rw [markedA_own s n u xs (clean_of_names hn h),wanted_eq,h]),collect_smul]
    rfl
  have D (a : Fin 2) : collect vs F (fun xs => orderD s n (mark u) u a a xs)=
      distinctWeight s u^n • tensorWord s n vs (auxEntry s u a a vs F) := by
    rw [collect_congr vs F _ _ (fun xs h => markedD_own s n u a a xs (clean_of_names hn h)),collect_smul]
    exact congrArg (distinctWeight s u^n • ·) (wanted_auxiliary s n u a a vs F)
  have V : (∑ a : Fin 2,tensorWord s n vs (auxEntry s u a a vs F))=C • tensorWord s n vs F := by
    rw [tensor_sum_two,←tensorWord_smul]
    exact tensorWord_congr s n vs _ _ aux
  simp only [markedRow,A,D,←Finset.smul_sum,V,add_smul,smul_smul]

theorem reciprocal_exchange (s u v : K) (hu : u≠0) (hv : v≠0)
    (uz : distinctWeight s (u/v)≠0) (vz : distinctWeight s (v/u)≠0) (b : Fin 2) :
    exchange s (v/u) 0 b.succ/distinctWeight s (v/u)= -(exchange s (u/v) b.succ 0/distinctWeight s (u/v)) := by
  rw [←neg_div,div_eq_div_iff vz uz]
  have tw : b=0 ∨ b=1 := by omega
  rcases tw with rfl|rfl <;> simp (config := {decide := true}) [distinctWeight,exchange] <;> field_simp <;> ring

theorem marked_root (s : K) (n : ℕ) (u v : K) (vs : List K) (F : List (Fin 2) → K)
    (ne : u≠v) (hn : v∉vs) (hu : u≠0) (hv : v≠0) (uz : distinctWeight s (u/v)≠0) (vz : distinctWeight s (v/u)≠0)
    (C : K) (roots : equalWeight s v^n*wantedProduct s v vs=distinctWeight s v^n*C)
    (aux : ∀ d ds,ds.length=vs.length → (∑ c : Fin 2,auxEntry s v d c vs (fun cs => F (c::cs)) ds)=C*F (d::ds)) :
    markedRow s n u (mark v) (v::vs) F=0 := by
  let k (i : Fin 2) := exchange s (u/v) i.succ 0/distinctWeight s (u/v)
  let t := distinctWeight s v^n
  let f (a : Fin 2) (ds : List (Fin 2)) := F (a::ds)
  let B (a : Fin 2) := create s u a
  let Z (a : Fin 2) := tensorWord s n vs (f a)
  let V (a c : Fin 2) := tensorWord s n vs (auxEntry s v a c vs (f c))
  have A (c : Fin 2) : collect vs (f c) (fun xs => orderA s n (mark v) u ((v,c)::xs))=
      (k c*(t*C)) • B c (Z c) := by
    rw [collect_congr vs (f c) _ (fun xs => (k c*(t*C)) • B c (creationWord s n xs)) (fun xs e => by
      rw [markedA_first s n u v c xs ne (clean_of_names hn e),wanted_eq,e,reciprocal_exchange s u v hu hv uz vz]
      change -(-k c*equalWeight s v^n*wantedProduct s v vs) • _=_
      rw [mul_assoc,roots,neg_mul,neg_neg]),collect_smul,←collect_map]
    rfl
  have D (a c : Fin 2) : collect vs (f c) (fun xs => orderD s n (mark v) u a a ((v,c)::xs))=
      -(k a*t) • B a (V a c) := by
    rw [collect_congr vs (f c) _ _ (fun xs e => markedD_first s n u v a a c xs ne (clean_of_names hn e)),collect_smul,←collect_map]
    exact congrArg (fun z => -(k a*t) • B a z) (wanted_auxiliary s n v a c vs (f c))
  have coeff (a : Fin 2) : (∑ c,V a c)=C • Z a := by
    change (∑ c : Fin 2,tensorWord s n vs _)=C • tensorWord s n vs _
    rw [tensor_sum_two,←tensorWord_smul]
    exact tensorWord_congr s n vs _ _ (aux a)
  change (∑ c : Fin 2,collect vs (f c) (fun xs => orderA s n (mark v) u ((v,c)::xs)))+
    (∑ a : Fin 2,∑ c : Fin 2,collect vs (f c) (fun xs => orderD s n (mark v) u a a ((v,c)::xs)))=0
  simp_rw [A,D,←Finset.smul_sum,←map_sum,coeff,map_smul,smul_smul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro a _
  module

end Baxter.XYZ.Honeycomb.Bethe
