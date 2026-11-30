/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheFamily

/-! Spectator separation for the two Cartan blocks of a row.
Only the common rapidities and their local nonzero weights enter. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

def markedRow (s : K) (n : ℕ) (u : K) (h : K → K) (vs : List K) (F : List (Fin 2) → K) :=
  collect vs F (fun xs => orderA s n h u xs)+∑ a : Fin 2,collect vs F (fun xs => orderD s n h u a a xs)

structure Spectators (s u : K) (vs : List K) (S : Finset K) : Prop where
  external : u∈S
  roots : ∀ v∈vs,v∈S
  nz : ∀ v∈S,v≠0
  distinct : ∀ v∈S,distinctWeight s v≠0
  equal : ∀ v∈S,equalWeight s v≠0
  ratio : Set.InjOn (fun v => equalWeight s v/distinctWeight s v) S
  inverseRatio : Set.InjOn (fun v => distinctWeight s v/equalWeight s v) S
  cross : ∀ v∈S,∀ w∈S,v≠w → distinctWeight s (v/w)≠0

theorem regular_packet (s : K) (S : Finset K) (u : K) (xs : Rapidities K) (hu : u∈S)
    (mem : ∀ p∈xs,p.1∈S) (unique : (u::xs.map Prod.fst).Nodup)
    (nz : ∀ v∈S,v≠0) (cross : ∀ v∈S,∀ w∈S,v≠w → distinctWeight s (v/w)≠0) :
    regularOrder s u xs := by
  induction xs generalizing u with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨v,c⟩ := p
    have hv := mem (v,c) List.mem_cons_self
    have ns := List.nodup_cons.mp unique
    have ne : u≠v := fun e => ns.1 (e ▸ List.mem_cons_self)
    have tail (p) (hp : p∈xs) := mem p (List.mem_cons_of_mem _ hp)
    exact ⟨nz u hu,nz v hv,cross u hu v hv ne,cross v hv u hu ne.symm,
      ih u hu tail (List.nodup_cons.mpr ⟨fun h => ns.1 (List.mem_cons_of_mem _ h),ns.2.tail⟩),
      ih v hv tail ns.2⟩

theorem marked_transport (s : K) (n : ℕ) (u : K) (vs ws : List K) (F G : List (Fin 2) → K)
    (S : Finset K) (win : Spectators s u vs S) (uniq : (u::vs).Nodup) (p : vs.Perm ws)
    (eq : ∀ N,tensorWord s N vs F=tensorWord s N ws G) (h : K → K) :
    markedRow s n u h vs F=markedRow s n u h ws G := by
  let common (xs : Rapidities K) := xs.map Prod.fst=vs ∨ xs.map Prod.fst=ws
  have names (xs : Rapidities K) (hc : common xs) : (xs.map Prod.fst).Perm vs := by
    rcases hc with e|e
    · rw [e]
    · rw [e]; exact p.symm
  have mem (xs : Rapidities K) (hc : common xs) (q : K × Fin 2) (hq : q∈xs) : q.1∈S :=
    win.roots _ ((names xs hc).mem_iff.mp (List.mem_map_of_mem hq))
  have reg (xs : Rapidities K) (hc : common xs) :=
    regular_packet s S u xs win.external (mem xs hc) (((names xs hc).cons u).nodup_iff.mpr uniq) win.nz win.cross
  let P (w : K → K) := w u*(vs.map w).prod
  have prod (w : K → K) (xs : Rapidities K) (hc : common xs) : packet w u xs=P w := by
    have e := ((names xs hc).map w).prod_eq
    simpa only [packet,P,List.map_map,Function.comp_def] using congrArg (w u*·) e
  have nz (w : K → K) (hw : ∀ v∈S,w v≠0) : P w≠0 := by
    apply mul_ne_zero (hw u win.external)
    apply List.prod_ne_zero
    intro hz
    obtain ⟨z,hz,e⟩ := List.mem_map.mp hz
    exact hw z (win.roots z hz) e
  have A : collect vs F (fun xs => orderA s n h u xs)=collect ws G (fun xs => orderA s n h u xs) := by
    apply tensor_transport s n vs ws F G (fun k xs => terminalA s k u xs) (diagonal s u) false
      _ S win.ratio (P (distinctWeight s)) (nz _ win.distinct) _ _ _ eq h
    · intro m xs hc
      exact (orderA_actual s _ u xs (reg xs hc)).symm
    · intro m xs hc
      have E := inspect_orderA s m n (fun _ => 1) u xs ⟨win.distinct _ win.external,fun q hq => win.distinct _ (mem xs hc q hq)⟩
      change inspect false m (orderA s (n+m) (fun _ => 1) u xs)=P (distinctWeight s)^m • orderA s n _ u xs
      simpa only [prod _ xs hc,one_mul] using E
    · intro xs hc f g he
      exact orderA_congr s n u f g xs (he _ win.external) (fun q hq => he _ (mem xs hc q hq))
  unfold markedRow
  rw [A]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply tensor_transport s n vs ws F G (fun k xs => terminalD s k u a a xs) (lower s u a a) true
    _ S win.inverseRatio (P (equalWeight s)) (nz _ win.equal) _ _ _ eq h
  · intro m xs hc
    exact (orderD_actual s _ u a a xs (reg xs hc)).symm
  · intro m xs hc
    change inspect true m (orderD s (n+m) (fun _ => 1) u a a xs)=P (equalWeight s)^m • orderD s n _ u a a xs
    have E := inspect_orderD s m n (fun _ => 1) u a a xs ⟨win.equal _ win.external,fun q hq => win.equal _ (mem xs hc q hq)⟩
    simpa only [prod _ xs hc,one_mul] using E
  · intro xs hc f g he
    exact orderD_congr s n u a a f g xs (he _ win.external) (fun q hq => he _ (mem xs hc q hq))

end Baxter.XYZ.Honeycomb.Bethe
