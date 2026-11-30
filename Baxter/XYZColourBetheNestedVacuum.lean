/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNestedRTT
import Baxter.XYZColourBetheVacuum

/-! Quantum inhomogeneities are conserved by all two-colour monodromy
entries. The vacuum is supported on a whole permutation class of sites. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

def thinVac : ThinWave K
  | [] => 1
  | (_,c)::xs => if c=0 then thinVac xs else 0

def vacuumFactor (w : K → K → K) (s t : K) (vs : List K) := (vs.map (fun z => w s (t/z))).prod

theorem thinVac_cons (s t r : K) (a b c : Fin 2) (xs : TaggedWord K) :
    thinEntry s t a b thinVac ((r,c)::xs)=
      (if c=0 then straight s (t/r) a.succ c.succ*thinEntry s t a b thinVac xs else 0)+
      (if a=0 then exchange s (t/r) a.succ c.succ*thinEntry s t c b thinVac xs else 0) := by
  change thinVertex s (t/r) a c (fun p j => thinSweep s t p xs (fun q ws => if q=b then thinVac ((r,j)::ws) else 0))=_
  have de (p j : Fin 2) : thinSweep s t p xs (fun q ws => if q=b then thinVac ((r,j)::ws) else 0)=
      if j=0 then thinEntry s t p b thinVac xs else 0 := by
    by_cases hj : j=0
    · simp [thinVac,hj,thinEntry]
    · simp [thinVac,hj,thin_zero]
  simp only [thinVertex,de,mul_ite,mul_zero]

private theorem thinVac_D (s t : K) (b : Fin 2) (xs : TaggedWord K) :
    thinEntry s t 1 b thinVac xs=if (1:Fin 2)=b then vacuumFactor distinctWeight s t (xs.map Prod.fst)*thinVac xs else 0 := by
  induction xs with
  | nil => simp [thinEntry,thinSweep,thinVac,vacuumFactor]
  | cons p xs ih =>
    obtain ⟨v,c⟩ := p
    rw [thinVac_cons,if_neg (by decide : (1:Fin 2)≠0),add_zero,ih]
    by_cases hc : c=0
    · subst c
      simp (config := {decide := true}) only [straight,distinctWeight,thinVac,vacuumFactor,List.map_cons,List.prod_cons,ite_true,if_false]
      split_ifs <;> ring
    · simp [hc,thinVac]

private theorem thinVac_A (s t : K) (xs : TaggedWord K) :
    thinEntry s t 0 0 thinVac xs=vacuumFactor equalWeight s t (xs.map Prod.fst)*thinVac xs := by
  induction xs with
  | nil => simp [thinEntry,thinSweep,thinVac,vacuumFactor]
  | cons p xs ih =>
    obtain ⟨v,c⟩ := p
    rw [thinVac_cons]
    have hh : c=0 ∨ c=1 := by omega
    rcases hh with rfl|rfl
    · simp [straight,exchange,thinVac,ih,equalWeight,vacuumFactor,mul_assoc]
    · simp [thinVac_D,thinVac]

theorem thin_tags (s t : K) (a : Fin 2) (xs : TaggedWord K) (F G : Fin 2 → ThinWave K)
    (h : ∀ i w,w.map Prod.fst=xs.map Prod.fst → F i w=G i w) :
    thinSweep s t a xs F=thinSweep s t a xs G := by
  induction xs generalizing a F G with
  | nil => exact h _ _ rfl
  | cons p xs ih =>
    obtain ⟨v,c⟩ := p
    apply congrArg (thinVertex s (t/v) a c)
    funext b j
    exact ih b _ _ (fun i w hw => h i ((v,j)::w) (by simp [hw]))

def thinPart (vs : List K) (f : ThinWave K) (xs : TaggedWord K) : K := by
  classical
  exact if (xs.map Prod.fst).Perm vs then f xs else 0

def thinSeed (vs : List K) : ThinWave K := thinPart vs thinVac

theorem thinEntry_part (s t : K) (a b : Fin 2) (vs : List K) (f : ThinWave K) :
    thinEntry s t a b (thinPart vs f)=thinPart vs (thinEntry s t a b f) := by
  funext xs
  change thinSweep s t a xs (fun j w => if j=b then thinPart vs f w else 0)=_
  by_cases hp : (xs.map Prod.fst).Perm vs
  · have eq := thin_tags s t a xs (fun j w => if j=b then thinPart vs f w else 0) (fun j w => if j=b then f w else 0)
      (fun j w hw => by simp [thinPart,hw,hp])
    rw [eq]; exact (if_pos hp).symm
  · have eq := thin_tags s t a xs (fun j w => if j=b then thinPart vs f w else 0) (fun _ _ => 0)
      (fun j w hw => by simp [thinPart,hw,hp])
    rw [eq,thin_zero]; exact (if_neg hp).symm

theorem thin_seed_A (s t : K) (vs : List K) :
    thinEntry s t 0 0 (thinSeed vs)=vacuumFactor equalWeight s t vs • thinSeed vs := by
  rw [thinSeed,thinEntry_part]
  funext xs
  by_cases h : (xs.map Prod.fst).Perm vs
  · simp only [thinPart,if_pos h,Pi.smul_apply,smul_eq_mul,thinVac_A,vacuumFactor]
    rw [(h.map _).prod_eq]
  · simp [thinPart,h]

theorem thin_seed_D (s t : K) (vs : List K) :
    thinEntry s t 1 1 (thinSeed vs)=vacuumFactor distinctWeight s t vs • thinSeed vs := by
  rw [thinSeed,thinEntry_part]
  funext xs
  by_cases h : (xs.map Prod.fst).Perm vs
  · simp only [thinPart,if_pos h,Pi.smul_apply,smul_eq_mul,thinVac_D,ite_true,vacuumFactor]
    rw [(h.map _).prod_eq]
  · simp [thinPart,h]

end Baxter.XYZ.Honeycomb.Bethe
