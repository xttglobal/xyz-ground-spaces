/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNestedExchange
import Baxter.XYZColourBetheRankOne

/-! Finite second-level on-shell identity for an inhomogeneous physical
two-colour row. The roots are distinct and avoid the displayed poles. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

def nestedWave (s : K) (vs ws : List K) : ThinWave K :=
  creationProduct (thinB s) (thinSeed vs) ws

def nestedValue (s u : K) (vs ws : List K) :=
  vacuumFactor equalWeight s u vs*scatteringProduct (forwardF s) u ws+
    vacuumFactor distinctWeight s u vs*scatteringProduct (backwardF s) u ws

open scoped Classical in
def nestedRoots (s : K) (vs ws : List K) := ∀ w∈ws,
  vacuumFactor equalWeight s w vs*scatteringProduct (forwardF s) w (ws.erase w)=
    vacuumFactor distinctWeight s w vs*scatteringProduct (backwardF s) w (ws.erase w)

omit [Field K] in
private theorem omit_sum_add {V : Type*} [AddCommMonoid V] (xs : List K)
    (F G : K → List K → V) : omitSum xs (fun w ys => F w ys+G w ys)=omitSum xs F+omitSum xs G := by
  induction xs generalizing F G with
  | nil => simp [omitSum]
  | cons v xs ih => simp only [omitSum,ih]; ac_rfl

open scoped Classical in
omit [Field K] in
private theorem omit_sum_zero {V : Type*} [AddCommMonoid V] (xs : List K) (F : K → List K → V)
    (hn : xs.Nodup) (hz : ∀ w∈xs,F w (xs.erase w)=0) : omitSum xs F=0 := by
  classical
  induction xs generalizing F with
  | nil => rfl
  | cons v xs ih =>
    have h := List.nodup_cons.mp hn
    have f := hz v List.mem_cons_self
    rw [List.erase_cons_head] at f
    rw [omitSum,f,zero_add]
    apply ih _ h.2
    intro w hw
    have ne : v≠w := fun e => h.1 (e ▸ hw)
    simpa [List.erase_cons,ne] using hz w (List.mem_cons_of_mem _ hw)

theorem nested_eigen (s u : K) (vs ws : List K) (hs : s≠0) (S : Set K) (hu : u∈S)
    (mem : ∀ w∈ws,w∈S) (nz : ∀ z∈S,z≠0) (inj : Set.InjOn (fun z : K => z^6) S)
    (avoid : ∀ v∈S,∀ w∈S,v≠w → equalWeight s (v/w)≠0) (unique : (u::ws).Nodup)
    (roots : nestedRoots s vs ws) :
    (thinEntry s u 0 0+thinEntry s u 1 1) (nestedWave s vs ws)=nestedValue s u vs ws • nestedWave s vs ws := by
  classical
  let B := thinB s
  let V := thinSeed vs
  let A := fun z => vacuumFactor equalWeight s z vs
  let D := fun z => vacuumFactor distinctWeight s z vs
  have neq {a b : K} (ha : a∈S) (hb : b∈S) (ne : a≠b) : a^6≠b^6 := fun e => ne (inj ha hb e)
  have comm (a) (ha : a∈S) (b) (hb : b∈S) (ne : a≠b) : B b*B a=B a*B b :=
    thin_B_commute (nz b hb) (avoid a ha b hb ne)
  have first := rankOne_action (forwardF s) (forwardG s) A (fun z => thinEntry s z 0 0) B V S
    (fun z _ => thin_seed_A s z vs) (fun a ha b hb ne => thin_A_exchange hs (nz a ha) (neq ha hb ne)) comm
    (fun a ha b hb c hc ab ac bc => forward_partial_fraction s a b c hs (neq ha hb ab) (neq ha hc ac) (neq hb hc bc))
    u hu ws mem unique
  have second := rankOne_action (backwardF s) (backwardG s) D (fun z => thinEntry s z 1 1) B V S
    (fun z _ => thin_seed_D s z vs) (fun a ha b hb ne => thin_D_exchange hs (nz b hb) (neq ha hb ne)) comm
    (fun a ha b hb c hc ab ac bc => backward_partial_fraction s a b c hs (neq ha hb ab) (neq ha hc ac) (neq hb hc bc))
    u hu ws mem unique
  have cancel : unwanted (forwardF s) (forwardG s) A B V u ws+unwanted (backwardF s) (backwardG s) D B V u ws=0 := by
    unfold unwanted
    rw [←omit_sum_add]
    apply omit_sum_zero ws _ unique.tail
    intro w hw
    have e := roots w hw
    change A w*scatteringProduct (forwardF s) w (ws.erase w)=D w*scatteringProduct (backwardF s) w (ws.erase w) at e
    rw [mul_assoc,e,backwardG]
    module
  change thinEntry s u 0 0 (creationProduct B V ws)+thinEntry s u 1 1 (creationProduct B V ws)=_
  rw [first,second]
  change _=(A u*scatteringProduct (forwardF s) u ws+D u*scatteringProduct (backwardF s) u ws) • creationProduct B V ws
  rw [add_smul]
  have add_sub (a b c d : ThinWave K) (hz : c+d=0) : (a-c)+(b-d)=a+b := by
    calc
      _=(a+b)-(c+d) := by abel
      _=_ := by rw [hz,sub_zero]
  exact add_sub _ _ _ _ cancel

end Baxter.XYZ.Honeycomb.Bethe
