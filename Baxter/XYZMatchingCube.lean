/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeNormalizationComponents

noncomputable section
namespace Baxter.XYZ.Honeycomb
namespace Cube

abbrev Row := Fin 3 → Fin 3

private def rows : Fin 6 → Row := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

private theorem rows_encode : ∀ f : Row, Function.Injective f → ∃! i : Fin 6, rows i = f := by unfold ExistsUnique; decide
private theorem rows_inj : Function.Injective rows := by decide

private def atCell (t : Fin 6 × Fin 6 × Fin 6) (u : Cell 2 2) : Row :=
  if u.1=0 then (if u.2=0 then id else rows t.1) else if u.2=0 then rows t.2.1 else rows t.2.2

private def codeColour (t : Fin 6 × Fin 6 × Fin 6) (e : Edge 2 2) := atCell t e.1 e.2

private instance (t : Fin 6 × Fin 6 × Fin 6) : Decidable (Proper (codeColour t)) :=
  inferInstanceAs (Decidable (∀ v : Cell 2 2 × Bool, ∀ i j : Fin 3,
    codeColour t (honeycombFace v i) = codeColour t (honeycombFace v j) → i=j))

private abbrev Codes := {t : Fin 6 × Fin 6 × Fin 6 // Proper (codeColour t)}

private def pinnedFrom (t : Codes) : Pinned 2 2 :=
  ⟨⟨codeColour t.val,t.property⟩, fun _ => rfl⟩

private def rowOf (c : Pinned 2 2) (u : Cell 2 2) : Fin 6 :=
  (rows_encode (fun j => c.val.val (u,j)) (c.val.property (u,false))).choose

private theorem rowOf_spec (c : Pinned 2 2) (u : Cell 2 2) :
    rows (rowOf c u) = fun j => c.val.val (u,j) :=
  (rows_encode _ (c.val.property (u,false))).choose_spec.1

private def codeOf (c : Pinned 2 2) := (rowOf c (0,1),rowOf c (1,0),rowOf c (1,1))

private theorem codeOf_spec (c : Pinned 2 2) : codeColour (codeOf c) = c.val.val := by
  funext e
  rcases e with ⟨⟨u,v⟩,j⟩
  fin_cases u <;> fin_cases v <;> first
  | exact (c.property j).symm
  | exact congrFun (rowOf_spec c (0,1)) j
  | exact congrFun (rowOf_spec c (1,0)) j
  | exact congrFun (rowOf_spec c (1,1)) j

private def pinnedEquiv : Codes ≃ Pinned 2 2 where
  toFun := pinnedFrom
  invFun c := ⟨codeOf c,(codeOf_spec c).symm ▸ c.val.property⟩
  left_inv t := by
    apply Subtype.ext
    exact Prod.ext (rows_inj (rowOf_spec (pinnedFrom t) (0,1))) (Prod.ext
      (rows_inj (rowOf_spec (pinnedFrom t) (1,0))) (rows_inj (rowOf_spec (pinnedFrom t) (1,1))))
  right_inv c := Subtype.ext (Subtype.ext (codeOf_spec c))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem code_count : Nat.card Codes = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem colouring_count : Nat.card (Colouring 2 2) = 24 := by
  rw [labelled_card_eq,← Nat.card_congr pinnedEquiv,code_count]

private abbrev Dirs := Cell 2 2 → Fin 3

private def whiteOnce (d : Dirs) := ∀ w : Cell 2 2, ∃! j, d (honeycombFace (w,true) j).1 = j

private instance (d : Dirs) : Decidable (whiteOnce d) :=
  by unfold whiteOnce ExistsUnique; infer_instance

private abbrev DirectionCodes := {d : Dirs // whiteOnce d}

private def matchingFrom (d : DirectionCodes) : Matching 2 2 :=
  ⟨Finset.univ.filter (fun e => d.val e.1=e.2),fun v => by
    obtain ⟨u,b⟩ := v
    cases b
    · exact ⟨d.val u,by simp [honeycombFace],fun i hi => (Finset.mem_filter.mp hi).2.symm⟩
    · simpa only [Finset.mem_filter,Finset.mem_univ,true_and,show ∀ j,(honeycombFace (u,true) j).2=j from fun _ => rfl] using d.property u⟩

private theorem matchingFrom_mem (d : DirectionCodes) (e : Edge 2 2) :
    e ∈ (matchingFrom d).val ↔ d.val e.1 = e.2 :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

private def dirOf (M : Matching 2 2) (u : Cell 2 2) : Fin 3 := (M.property (u,false)).choose

private theorem dirOf_mem (M : Matching 2 2) (u : Cell 2 2) : (u,dirOf M u) ∈ M.val :=
  (M.property (u,false)).choose_spec.1

private theorem dirOf_spec (M : Matching 2 2) (e : Edge 2 2) : dirOf M e.1=e.2 ↔ e ∈ M.val := by
  rcases e with ⟨u,j⟩
  constructor
  · intro h
    simpa only [h] using dirOf_mem M u
  · exact fun h => ((M.property (u,false)).choose_spec.2 _ h).symm

set_option maxHeartbeats 2000000 in
private def dirEquiv : DirectionCodes ≃ Matching 2 2 where
  toFun := matchingFrom
  invFun M := ⟨dirOf M,fun w => by simpa only [← dirOf_spec,show ∀ j,(honeycombFace (w,true) j).2=j from fun _ => rfl] using M.property (w,true)⟩
  left_inv d := by
    apply Subtype.ext
    funext u
    exact ((matchingFrom_mem d _).mp (dirOf_mem (matchingFrom d) u)).symm
  right_inv M := by
    apply Subtype.ext
    ext e
    exact (matchingFrom_mem _ e).trans (dirOf_spec M e)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem direction_count : Nat.card DirectionCodes = 9 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem matching_count : Nat.card (Matching 2 2) = 9 := (Nat.card_congr dirEquiv).symm.trans direction_count

open scoped Classical

private theorem one_or_two (M : Matching 2 2) : cycleCount M = 1 ∨ cycleCount M = 2 := by
  have h := honeycomb_cycle_bound 2 2 (by decide) (by decide) M
  have hp : 0 < cycleCount M := Nat.card_pos
  omega

private theorem split_sum (f : ℕ → ℕ) :
    ∑ M : Matching 2 2, f (cycleCount M) =
      (Finset.univ.filter (fun M : Matching 2 2 => cycleCount M=1)).card * f 1 +
      (Finset.univ.filter (fun M : Matching 2 2 => cycleCount M=2)).card * f 2 := by
  calc
    _ = ∑ M : Matching 2 2, ((if cycleCount M=1 then f 1 else 0) +
        (if cycleCount M=2 then f 2 else 0)) := Finset.sum_congr rfl fun M _ => by
          rcases one_or_two M with h|h <;> simp [h]
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]; simp

theorem cycle_statistics :
    (Finset.univ.filter (fun M : Matching 2 2 => cycleCount M=1)).card = 6 ∧
    (Finset.univ.filter (fun M : Matching 2 2 => cycleCount M=2)).card = 3 := by
  have h := split_sum (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ← Nat.card_eq_fintype_card,matching_count] at h
  have p := (honeycomb_matching_identity 2 2 (by decide) (by decide)).trans (split_sum (fun n => 2^n))
  rw [colouring_count] at p
  norm_num at p
  omega

theorem weight : matchingWeight 2 2 = 84 := by
  rw [matchingWeight,split_sum (fun c => (2*2+1-c)*2^c),cycle_statistics.1,cycle_statistics.2]
  decide

end Cube
end Baxter.XYZ.Honeycomb
