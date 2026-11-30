/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNestedVacuum

/-! The two-colour wave transforms by the local intertwiner when two
adjacent first-level inhomogeneities exchange places. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

def thinCov (s : K) (H : ThinWave K) := ∀ (pre post : TaggedWord K) (v w : K), v≠0 →
  ∀ a b : Fin 2, thinVertex s (v/w) a b (fun i j => H (pre++(w,j)::(v,i)::post))=
    equalWeight s (v/w)*H (pre++(v,a)::(w,b)::post)

private theorem vertex_scale (s t k : K) (a b : Fin 2) (F : Fin 2 → Fin 2 → K) :
    thinVertex s t a b (fun i j => k*F i j)=k*thinVertex s t a b F := by
  unfold thinVertex
  ring

private theorem vertex_slide (s t u : K) (x y a b : Fin 2) (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K) :
    thinVertex s t x y (fun i j => thinVertex s u a b (fun p q => F i j p q))=
    thinVertex s u a b (fun p q => thinVertex s t x y (fun i j => F i j p q)) := by
  unfold thinVertex
  ring

private theorem cov_cons (s : K) {H : ThinWave K} (h : thinCov s H) (d : K × Fin 2) :
    thinCov s (fun xs => H (d::xs)) := fun pre post v w hv a b => h (d::pre) post v w hv a b

private theorem sweep_swap (s t v w : K) (hv : v≠0) (x a b : Fin 2) (post : TaggedWord K)
    (F : Fin 2 → ThinWave K) (h : ∀ i,thinCov s (F i)) :
    thinVertex s (v/w) a b (fun p q => thinSweep s t x ((w,q)::(v,p)::post) F)=
      equalWeight s (v/w)*thinSweep s t x ((v,a)::(w,b)::post) F := by
  let A (k i j : Fin 2) := thinSweep s t k post (fun l tail => F l ((w,j)::(v,i)::tail))
  have Y := thin_yang_baxter s (t/v) (v/w) A x a b
  rw [div_mul_div_cancel₀ hv] at Y
  change thinVertex _ _ a b (fun j l => thinVertex _ _ x l (fun p r => thinVertex _ _ p j (fun k i => A k i r)))=_ 
  rw [←Y]
  have contract (k i j : Fin 2) : thinVertex s (v/w) i j (A k)=
      equalWeight s (v/w)*thinSweep s t k post (fun l tail => F l ((v,i)::(w,j)::tail)) := by
    unfold A thinVertex
    rw [←thin_linear]
    rw [←thin_mul]
    congr 1
    funext l tail
    exact h l [] tail v w hv i j
  simp_rw [contract,vertex_scale]
  rfl

theorem thinSweep_cov (s t : K) (x : Fin 2) (F : Fin 2 → ThinWave K) (h : ∀ i,thinCov s (F i)) :
    thinCov s (fun xs => thinSweep s t x xs F) := by
  intro pre post v w hv a b
  induction pre generalizing x F with
  | nil => exact sweep_swap s t v w hv x a b post F h
  | cons d pre ih =>
    obtain ⟨r,c⟩ := d
    simp only [List.cons_append,thinSweep]
    rw [vertex_slide]
    have step (p j : Fin 2) :=
      ih p (fun i tail => F i ((r,j)::tail)) (fun i => cov_cons s (h i) (r,j))
    simp_rw [step,vertex_scale]

theorem thinEntry_cov (s t : K) (a b : Fin 2) (H : ThinWave K) (h : thinCov s H) :
    thinCov s (thinEntry s t a b H) := by
  apply thinSweep_cov
  intro i
  by_cases e : i=b
  · simpa only [if_pos e] using h
  · simp only [if_neg e]
    intro pre post v w hv p q
    simp [thinVertex]

private theorem thinVac_append (p q : TaggedWord K) : thinVac (p++q)=thinVac p*thinVac q := by
  induction p with
  | nil => simp [thinVac]
  | cons d p ih => obtain ⟨r,c⟩ := d; by_cases h : c=0 <;> simp [thinVac,h,ih]

theorem thinSeed_cov (s : K) (vs : List K) : thinCov s (thinSeed vs) := by
  intro pre post v w hv a b
  let l := pre.map Prod.fst
  let r := post.map Prod.fst
  have perm : (l++w::v::r).Perm (l++v::w::r) := (List.Perm.swap v w r).append_left l
  have tag : (l++w::v::r).Perm vs ↔ (l++v::w::r).Perm vs :=
    ⟨fun h => perm.symm.trans h, fun h => perm.trans h⟩
  unfold thinVertex thinSeed thinPart
  simp only [List.map_append,List.map_cons,thinVac_append]
  by_cases ht : (l++v::w::r).Perm vs
  · have ht' := tag.mpr ht
    change (pre.map Prod.fst++v::w::post.map Prod.fst).Perm vs at ht
    change (pre.map Prod.fst++w::v::post.map Prod.fst).Perm vs at ht'
    fin_cases a <;> fin_cases b <;> simp [thinVac,straight,exchange,equalWeight,ht,ht']
  · have ht' : ¬(l++w::v::r).Perm vs := fun e => ht (tag.mp e)
    change ¬(pre.map Prod.fst++v::w::post.map Prod.fst).Perm vs at ht
    change ¬(pre.map Prod.fst++w::v::post.map Prod.fst).Perm vs at ht'
    simp [ht,ht']

end Baxter.XYZ.Honeycomb.Bethe
