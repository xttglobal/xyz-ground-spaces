/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheGaugeBridgeOuter
import Baxter.XYZColourBetheNestedEigen
import Baxter.XYZColourRootProduct

/-! The finite nested Bethe coefficient in the two gradations.  Each outer
creation gives a factor v² after contraction with the reversed nested wave.
Each inner creation gives w².  The powers of s³ count the input zero
colours encountered at both levels. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open GaugeBridge
variable {K : Type*} [Field K]

private theorem nestedWave_innerWord (s : K) (vs ws : List K) :
    nestedWave s vs ws=innerWord s (thinSeed vs) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change thinEntry s w 0 1 (nestedWave s vs ws)=thinEntry s w 0 1 (innerWord s (thinSeed vs) ws)
    rw [ih]

def nestedGaugeFactor (s : K) (vs ws : List K) (cs : List (Fin 3)) :=
  (s^3)^(zeroExponent (cs.count 0) vs.length + zeroExponent (vs.length-ws.length) ws.length)*
    squares vs*squares ws

theorem nestedGaugeFactor_ne_zero (s : K) (vs ws : List K) (cs : List (Fin 3))
    (hs : s≠0) (hv : ∀ v∈vs,v≠0) (hw : ∀ w∈ws,w≠0) : nestedGaugeFactor s vs ws cs≠0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hs)) (squares_ne_zero vs hv))
    (squares_ne_zero ws hw)

/-- Exact component identity for the principal-gradation Bethe tensor
contracted with the reversed tagged, inhomogeneous, second-level wave. -/
theorem tensorWord_nested_gauge (s : K) (n : ℕ) (vs ws : List K) (cs : List (Fin 3))
    (hs : s≠0) (hv : ∀ v∈vs,v≠0) (hw : ∀ w∈ws,w≠0) (len : cs.length=n) :
    tensorWord s n vs (fun bs => nestedWave s vs ws ((vs.zip bs).reverse)) cs =
      nestedGaugeFactor s vs ws cs *
        normNested (s^3) (vs.map fun v => v^6/s^3) (ws.map fun w => w^6/(s^3)^2) cs := by
  let r := s^3
  let xs := vs.map fun v => v^6/r
  let ys := ws.map fun w => w^6/r^2
  let X (i : ℕ) := xs.reverse[i]?.getD 1
  let z (i : ℕ) := vs.reverse[i]?.getD 1
  let C := r^zeroExponent (vs.length-ws.length) ws.length*squares ws
  have hz (i : ℕ) : z i≠0 := by
    cases e : vs.reverse[i]? with
    | none => simp [z,e]
    | some v =>
      simpa only [z,e,Option.getD_some] using hv v
        (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i,e⟩))
  have hX (i : ℕ) (hi : i<vs.length) : z i^6=s^3*X i := by
    have h : i<vs.reverse.length := by simpa using hi
    simp [X,xs,z,←List.map_reverse,List.getElem?_map,List.getElem?_eq_getElem h,r]
    field_simp [hs]
  have fst (ds : List (Fin 2)) (le : ds.length=vs.length) :
      (bindTags z 0 ds).map Prod.fst=vs.reverse := by
    apply List.ext_getElem
    · simp [bindTags,le]
    · intro i _ hi
      simp [bindTags,z,List.getElem?_eq_getElem hi]
  have seedEq (ds : List (Fin 2)) (le : ds.length=vs.length) :
      siteGauge z 0 ds*thinSeed vs (bindTags z 0 ds)=normVac ds := by
    have hp : ((bindTags z 0 ds).map Prod.fst).Perm vs := by
      rw [fst ds le]
      exact List.reverse_perm _
    simpa only [thinSeed,thinPart,if_pos hp] using thinVac_gauge (K:=K) z 0 ds
  have terminal (acc : TaggedWord K) (tags : acc.map Prod.fst=vs.reverse) :
      taggedGauge acc*nestedWave s vs ws acc=C*normInner r X ys (acc.map Prod.snd) := by
    have lengthEq : acc.length=vs.length := by simpa using congrArg List.length tags
    let ds := acc.map Prod.snd
    have le : ds.length=vs.length := by simp [ds,lengthEq]
    have bind : bindTags z 0 ds=acc := by
      apply List.ext_getElem
      · simp [bindTags,ds]
      · intro i _ hi
        simp [bindTags,ds,z,←tags,List.getElem?_eq_getElem hi]
    have G := inner_gauge s hs z X hz vs.length hX (thinSeed vs) seedEq ws hw ds le
    rw [←taggedGauge_bind,bind,←nestedWave_innerWord] at G
    change _=r^(zeroExponent (ds.count 0) ws.length)*squares ws*normInner r X ys ds at G
    rw [G]
    change _=C*normInner r X ys ds
    by_cases h : ds.count 0+ws.length=ds.length
    · have cnt : ds.count 0=vs.length-ws.length := by omega
      rw [cnt]
    · have zero := normInner_support r X ys ds (by simpa [ys] using h)
      rw [zero,mul_zero,mul_zero]
  have G := outer_gauge s hs n vs.reverse (nestedWave s vs ws) C (normInner r X ys)
    terminal vs hv [] (by simp) cs len
  simp only [taggedGauge,List.map_nil,List.prod_nil,one_mul,outerWord,List.append_nil] at G
  rw [G]
  unfold nestedGaugeFactor normNested
  dsimp only [C,X,xs,ys,r]
  rw [pow_add]
  ring

theorem tensorWord_nested_gauge_ne_zero_iff (s : K) (n : ℕ) (vs ws : List K)
    (cs : List (Fin 3)) (hs : s≠0) (hv : ∀ v∈vs,v≠0) (hw : ∀ w∈ws,w≠0)
    (len : cs.length=n) :
    tensorWord s n vs (fun bs => nestedWave s vs ws ((vs.zip bs).reverse)) cs≠0 ↔
      normNested (s^3) (vs.map fun v => v^6/s^3) (ws.map fun w => w^6/(s^3)^2) cs≠0 := by
  rw [tensorWord_nested_gauge s n vs ws cs hs hv hw len]
  simp [nestedGaugeFactor_ne_zero s vs ws cs hs hv hw]

private theorem lift_data (q : ℂ) (hq : q≠0) (vs : List ℂ) (θ : List ℝ)
    (h : vs.map (fun v => v^6)=θ.map (fun t => q*circleValue t)) :
    (∀ v∈vs,v≠0) ∧ vs.map (fun v => v^6/q)=θ.map circleValue := by
  constructor
  · intro v hv e
    have mem : v^6 ∈ θ.map (fun t => q*circleValue t) :=
      h ▸ List.mem_map_of_mem (f:=fun v : ℂ => v^6) hv
    obtain ⟨t,_,eq⟩ := List.mem_map.mp mem
    have nz : q*circleValue t≠0 := mul_ne_zero hq (Complex.exp_ne_zero _)
    exact nz (by simpa [e] using eq)
  · have E := congrArg (List.map fun t : ℂ => t/q) h
    simpa [List.map_map,Function.comp_def,hq] using E

/-- Physical rapidities may be any sixth-root lifts of the prescribed circle
parameters. Their gauge factor is nonzero for every nonzero deformation. -/
theorem physical_nested_gauge (s : ℂ) (n : ℕ) (vs ws : List ℂ) (θ φ : List ℝ)
    (cs : List (Fin 3)) (hs : s≠0)
    (hv : vs.map (fun v => v^6)=θ.map (fun t => s^3*circleValue t))
    (hw : ws.map (fun w => w^6)=φ.map (fun t => (s^3)^2*circleValue t))
    (len : cs.length=n) :
    nestedGaugeFactor s vs ws cs≠0 ∧
    tensorWord s n vs (fun bs => nestedWave s vs ws ((vs.zip bs).reverse)) cs =
      nestedGaugeFactor s vs ws cs*normNested (s^3) (θ.map circleValue) (φ.map circleValue) cs := by
  obtain ⟨vNZ,vX⟩ := lift_data _ (pow_ne_zero 3 hs) vs θ hv
  obtain ⟨wNZ,wY⟩ := lift_data _ (pow_ne_zero 2 (pow_ne_zero 3 hs)) ws φ hw
  exact ⟨nestedGaugeFactor_ne_zero s vs ws cs hs vNZ wNZ,by
    rw [tensorWord_nested_gauge s n vs ws cs hs vNZ wNZ len,vX,wY]⟩

theorem physical_nested_gauge_ne_zero_iff (s : ℂ) (n : ℕ) (vs ws : List ℂ) (θ φ : List ℝ)
    (cs : List (Fin 3)) (hs : s≠0)
    (hv : vs.map (fun v => v^6)=θ.map (fun t => s^3*circleValue t))
    (hw : ws.map (fun w => w^6)=φ.map (fun t => (s^3)^2*circleValue t))
    (len : cs.length=n) :
    tensorWord s n vs (fun bs => nestedWave s vs ws ((vs.zip bs).reverse)) cs≠0 ↔
      normNested (s^3) (θ.map circleValue) (φ.map circleValue) cs≠0 := by
  obtain ⟨nz,eq⟩ := physical_nested_gauge s n vs ws θ φ cs hs hv hw len
  rw [eq]
  simp [nz]

end Baxter.XYZ.Honeycomb.Bethe
