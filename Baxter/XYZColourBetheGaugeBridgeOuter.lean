/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheGaugeBridgeInner
import Baxter.XYZColourBetheAuxiliary

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe.GaugeBridge
variable {K : Type*} [Field K]

private theorem siteGauge_one {d : ℕ} (k : ℕ) (cs : List (Fin (d+2))) :
    siteGauge (fun _ => (1:K)) k cs=1 := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => simp [siteGauge,ih]

private theorem sweep_row (s u : K) (k : ℕ) (a : Fin 3) (cs : List (Fin 3))
    (F : Fin 3 → Wave K) :
    sweep s u a cs F=row (fun _ => straight s u) (fun _ => exchange s u) k a cs F := by
  induction cs generalizing k a F with
  | nil => rfl
  | cons c cs ih => simp only [sweep,applyVertex,row,←ih]

theorem outer_row_gauge (s v : K) (hs : s≠0) (hv : v≠0) (cs : List (Fin 3))
    (F : Fin 3 → Wave K) :
    sweep s v 0 cs F=(s^3)^(cs.count 0)*normSweep (s^3) (fun _ => v^6/s^3) 0 0 cs
      (fun b ds => v^(2*b.val)*F b ds) := by
  have loc (a c : Fin 3) := local_gauges (d:=1) s v 1 (v^6/s^3) hv one_ne_zero
    (by field_simp [hs]) id 0 Function.injective_id (fun _ => rfl) a c
  have g := row_gauge (s^3) v (fun _ => v^6/s^3) (fun _ => 1)
    (fun _ => straight s v) (fun _ => exchange s v)
    (fun _ a c => by simpa only [id_eq,div_one] using (loc a c).1)
    (fun _ a c => by simpa only [id_eq,div_one] using (loc a c).2) 0 0 cs F
  rw [sweep_row s v 0]
  simpa only [siteGauge_one,Fin.val_zero,Nat.mul_zero,pow_zero,one_mul,mul_one] using g

/-- Accumulated first-level rapidities and colours are paired in the reverse
order in which the creation operators are contracted. -/
def outerWord (s : K) (n : ℕ) (vs : List K) (acc : TaggedWord K) (H : ThinWave K) : Wave K :=
  tensorWord s n vs (fun bs => H ((vs.zip bs).reverse++acc))

private theorem outerWord_cons (s v : K) (n : ℕ) (vs : List K) (acc : TaggedWord K)
    (H : ThinWave K) (cs : List (Fin 3)) :
    outerWord s n (v::vs) acc H cs=sweep s v 0 cs
      (fun b ds => Fin.cases 0 (fun j => outerWord s n vs ((v,j)::acc) H ds) b) := by
  unfold outerWord
  rw [tensorWord_cons,Fin.sum_univ_two]
  simp only [List.zip_cons_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Pi.add_apply]
  let W (j : Fin 2) := tensorWord s n vs (fun bs => H ((vs.zip bs).reverse++(v,j)::acc))
  change sweep s v 0 cs (fun b ds => if b=(0:Fin 2).succ then W 0 ds else 0) +
    sweep s v 0 cs (fun b ds => if b=(1:Fin 2).succ then W 1 ds else 0)=_
  have add := sweep_linear s v (1:K) 1 0 cs
    (fun b ds => if b=(0:Fin 2).succ then W 0 ds else 0)
    (fun b ds => if b=(1:Fin 2).succ then W 1 ds else 0)
  simp only [one_mul] at add
  rw [←add]
  congr 1
  funext b ds
  fin_cases b <;> simp (config := {decide := true}) [W] <;> rfl

private theorem vacuum_eq_norm (cs : List (Fin 3)) : vacuum (A:=K) cs=normVac cs := by
  induction cs with
  | nil => simp [vacuum,normVac]
  | cons c cs ih => by_cases h : c=0 <;> simp [vacuum,h,ih,normVac]

theorem outer_gauge (s : K) (hs : s≠0) (n : ℕ) (total : List K) (H : ThinWave K)
    (C : K) (F : List (Fin 2) → K)
    (terminal : ∀ acc : TaggedWord K,acc.map Prod.fst=total →
      taggedGauge acc*H acc=C*F (acc.map Prod.snd))
    (vs : List K) (hv : ∀ v∈vs,v≠0) (acc : TaggedWord K)
    (tags : vs.reverse++acc.map Prod.fst=total) (cs : List (Fin 3)) (len : cs.length=n) :
    taggedGauge acc*outerWord s n vs acc H cs =
      (s^3)^zeroExponent (cs.count 0) vs.length*squares vs*C*
        normOuter (s^3) F (vs.map fun v => v^6/s^3) (acc.map Prod.snd) cs := by
  induction vs generalizing acc cs with
  | nil =>
    have ht := terminal acc (by simpa using tags)
    change taggedGauge acc*(H ([]++acc)*lengthPart n vacuum cs)=_
    simp only [List.nil_append,lengthPart,if_pos len,vacuum_eq_norm,List.length_nil,
      zeroExponent,pow_zero,squares,List.map_nil,List.prod_nil,one_mul,normOuter]
    rw [←mul_assoc,ht,mul_assoc]
  | cons v vs ih =>
    rw [outerWord_cons,outer_row_gauge s v hs (hv v List.mem_cons_self)]
    let xs := vs.map fun z => z^6/s^3
    let tailWave (j : Fin 2) (ds : List (Fin 3)) :=
      normOuter (s^3) F xs (j::acc.map Prod.snd) ds
    let q := v^2*((s^3)^zeroExponent (cs.count 0+1) vs.length*squares vs*C)
    let J (b : Fin 3) (ds : List (Fin 3)) : K :=
      Fin.cases (0:K) (fun j => outerWord s n vs ((v,j)::acc) H ds) b
    have step := normSweep_congr (s^3) (fun _ => v^6/s^3) 0 (0 : Fin 3) cs
      (fun b ds => taggedGauge acc*(v^(2*b.val)*J b ds))
      (fun b ds => q*Fin.cases (0:K) (fun j => tailWave j ds) b) (by
        intro b ds le
        refine Fin.cases ?_ (fun j => ?_) b
        · intro _; simp [J]
        · intro hcount
          simp only [List.count_cons_of_ne (Fin.succ_ne_zero _),List.count_cons_self] at hcount
          have e := ih (fun u h => hv u (List.mem_cons_of_mem _ h)) ((v,j)::acc)
            (by simpa using tags) ds (le.trans len)
          change (v^(2*j.val)*taggedGauge acc)*_=_ at e
          simp only [J,Fin.cases_succ,tailWave,q,Fin.val_succ,Nat.mul_add,pow_add,Nat.mul_one]
          rw [show taggedGauge acc*(v^(2*j.val)*v^2*outerWord s n vs ((v,j)::acc) H ds) =
            v^2*((v^(2*j.val)*taggedGauge acc)*outerWord s n vs ((v,j)::acc) H ds) by ring,e,hcount]
          simp only [List.map_cons]
          dsimp [xs]; ring)
    change taggedGauge acc*((s^3)^(cs.count 0)*normSweep _ _ _ _ _ (fun b ds => v^(2*b.val)*J b ds))=_
    rw [mul_left_comm,←normSweep_mul,step,normSweep_mul]
    simp only [List.length_cons,zeroExponent,pow_add,List.map_cons,normOuter]
    change _ = _ * (v^2*squares vs)*C*_
    dsimp [q,tailWave,xs]
    ring

end Baxter.XYZ.Honeycomb.Bethe.GaugeBridge
