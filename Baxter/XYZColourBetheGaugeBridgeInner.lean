/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheGaugeBridgeRow
import Baxter.XYZColourBetheNestedVacuum

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe.GaugeBridge
variable {K : Type*} [Field K]

def bindTags (z : ℕ → K) (k : ℕ) (cs : List (Fin 2)) : TaggedWord K :=
  cs.mapIdx fun i c => (z (k+i),c)

omit [Field K] in
theorem bindTags_cons (z : ℕ → K) (k : ℕ) (c : Fin 2) (cs : List (Fin 2)) :
    bindTags z k (c::cs)=(z k,c)::bindTags z (k+1) cs := by
  simp [bindTags,List.mapIdx_cons,Nat.add_assoc,Nat.add_comm 1]

def taggedGauge (xs : TaggedWord K) := (xs.map fun p => p.1^(2*p.2.val)).prod

theorem taggedGauge_bind (z : ℕ → K) (k : ℕ) (cs : List (Fin 2)) :
    taggedGauge (bindTags z k cs)=siteGauge z k cs := by
  induction cs generalizing k with
  | nil => simp [bindTags,taggedGauge,siteGauge]
  | cons c cs ih =>
    rw [bindTags_cons]
    change z k^(2*c.val)*taggedGauge (bindTags z (k+1) cs)=_
    rw [ih,siteGauge]

theorem thinSweep_row (s u : K) (z : ℕ → K) (k : ℕ) (a : Fin 2) (cs : List (Fin 2))
    (F : Fin 2 → ThinWave K) :
    thinSweep s u a (bindTags z k cs) F =
      row (fun i p j => straight s (u/z i) p.succ j.succ)
        (fun i p j => exchange s (u/z i) p.succ j.succ) k a cs
        (fun b ds => F b (bindTags z k ds)) := by
  induction cs generalizing k a F with
  | nil => rfl
  | cons c cs ih =>
    simp only [bindTags_cons,thinSweep,thinVertex,row,ih]

theorem thin_row_gauge (s u : K) (hs : s≠0) (hu : u≠0) (z X : ℕ → K)
    (hz : ∀ i,z i≠0) (cs : List (Fin 2)) (hx : ∀ i,i<cs.length → z i^6=s^3*X i)
    (F : ThinWave K) :
    siteGauge z 0 cs * thinEntry s u 0 1 F (bindTags z 0 cs) =
      (s^3)^(cs.count 0) * normSweep (s^3) (fun i => (u^6/(s^3)^2)/X i) 0 0 cs
        (fun b ds => if b=1 then u^2*(siteGauge z 0 ds*F (bindTags z 0 ds)) else 0) := by
  let Y (i : ℕ) := (u/z i)^6 / s^3
  let L (i : ℕ) (a c : Fin 2) := straight s (u/z i) a.succ c.succ
  let R (i : ℕ) (a c : Fin 2) := exchange s (u/z i) a.succ c.succ
  have loc (i : ℕ) (a c : Fin 2) := local_gauges (d:=0) s u (z i) (Y i) hu (hz i)
    (by dsimp [Y]; field_simp [hs]) Fin.succ 1 (by intro a b h; exact Fin.succ_inj.mp h) (fun _ => rfl) a c
  change _ * thinSweep s u 0 (bindTags z 0 cs) (fun b w => if b=1 then F w else 0)=_
  rw [thinSweep_row]
  have G := row_gauge (s^3) u Y z L R (fun i a c => (loc i a c).1)
    (fun i a c => (loc i a c).2) 0 0 cs
    (fun b ds => if b=1 then F (bindTags z 0 ds) else 0)
  simp only [Fin.val_zero,Nat.mul_zero,pow_zero,one_mul] at G
  rw [G]
  congr 1
  have spec (i : ℕ) (_ : 0 ≤ i) (bound : i<0+cs.length) :
      Y i=(u^6/(s^3)^2)/X i := by
    have eq := hx i (by simpa using bound)
    have nz : X i≠0 := fun h => pow_ne_zero 6 (hz i) (by simpa [h] using eq)
    dsimp only [Y]
    rw [div_pow,eq]
    field_simp [hs,nz]
  rw [normSweep_sites _ _ _ _ _ _ _ spec]
  congr 1
  funext b ds
  by_cases hb : b=1 <;> simp [hb,mul_assoc]

theorem normInner_support (r : K) (X : ℕ → K) (ys : List K) (cs : List (Fin 2))
    (h : cs.count 0+ys.length≠cs.length) : normInner r X ys cs=0 := by
  induction ys generalizing cs with
  | nil =>
    apply if_neg
    intro all
    apply h
    simpa using List.count_eq_length.mpr (fun b hb => (all b hb).symm)
  | cons y ys ih =>
    rw [normInner]
    refine Eq.trans ?_ (normSweep_zero r (fun i => y/X i) 0 (0 : Fin 2) cs)
    apply normSweep_congr
    intro b ds len counts
    by_cases eq : b=1
    · subst b
      simp only [ite_true]
      apply ih
      simp only [List.count_cons_self,List.count_cons_of_ne (by decide : (1:Fin 2)≠0)] at counts
      simp only [List.length_cons] at h
      omega
    · simp [eq]

/-- Iterated physical creation operators with a general tagged seed. -/
def innerWord (s : K) (H : ThinWave K) (ws : List K) : ThinWave K :=
  ws.foldr (fun u f => thinEntry s u 0 1 f) H

theorem inner_gauge (s : K) (hs : s≠0) (z X : ℕ → K) (hz : ∀ i,z i≠0)
    (n : ℕ) (hx : ∀ i,i<n → z i^6=s^3*X i) (H : ThinWave K)
    (seedEq : ∀ ds : List (Fin 2),ds.length=n →
      siteGauge z 0 ds*H (bindTags z 0 ds)=normVac ds)
    (ws : List K) (hw : ∀ u∈ws,u≠0) (cs : List (Fin 2)) (len : cs.length=n) :
    siteGauge z 0 cs*innerWord s H ws (bindTags z 0 cs)=
      (s^3)^(zeroExponent (cs.count 0) ws.length)*squares ws*
        normInner (s^3) X (ws.map fun u => u^6/(s^3)^2) cs := by
  induction ws generalizing cs with
  | nil => simpa [innerWord,zeroExponent,squares,normInner] using seedEq cs len
  | cons u us ih =>
    change _ * thinEntry s u 0 1 (innerWord s H us) (bindTags z 0 cs)=_
    rw [thin_row_gauge s u hs (hw u List.mem_cons_self) z X hz cs (by simpa only [len] using hx)]
    let q := u^2*((s^3)^zeroExponent (cs.count 0+1) us.length*squares us)
    let ys := us.map fun w => w^6/(s^3)^2
    let endF (b : Fin 2) (ds : List (Fin 2)) := if b=1 then normInner (s^3) X ys ds else 0
    have step := normSweep_congr (s^3) (fun i => (u^6/(s^3)^2)/X i) 0 (0 : Fin 2) cs
      (fun b ds => if b=1 then u^2*(siteGauge z 0 ds*innerWord s H us (bindTags z 0 ds)) else 0)
      (fun b ds => q*endF b ds) (by
        intro b ds le cnt
        by_cases e : b=1
        · subst b
          simp only [List.count_cons_self,List.count_cons_of_ne (by decide : (1:Fin 2)≠0)] at cnt
          simp only [ite_true,endF,q,ys,ih (fun w h => hw w (List.mem_cons_of_mem _ h)) ds (le.trans len),cnt]
          ring
        · simp [endF,e])
    rw [step,normSweep_mul]
    simp only [List.length_cons,List.map_cons,normInner,zeroExponent,pow_add]
    change _ = _ * (u^2*squares us) * _
    dsimp [q,endF,ys]
    ring

theorem thinVac_gauge (z : ℕ → K) (k : ℕ) (cs : List (Fin 2)) :
    siteGauge z k cs*thinVac (bindTags z k cs)=normVac cs := by
  induction cs generalizing k with
  | nil => simp [siteGauge,bindTags,thinVac,normVac]
  | cons c cs ih =>
    rw [bindTags_cons]
    by_cases hc : c=0
    · subst c
      simpa [siteGauge,thinVac,normVac] using ih (k+1)
    · simp [hc,thinVac,normVac]

end Baxter.XYZ.Honeycomb.Bethe.GaugeBridge
