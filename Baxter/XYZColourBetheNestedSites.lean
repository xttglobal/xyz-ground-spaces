/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNestedVacuum
import Baxter.XYZColourBetheAuxiliary

/-! Reading the physical nested row at its last vertex, including its
polynomial value when the auxiliary rapidity equals the site rapidity. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

theorem thinSweep_snoc (s t v : K) (d a : Fin 2) (xs : TaggedWord K) (F : Fin 2 → ThinWave K) :
    thinSweep s t a (xs++[(v,d)]) F=thinSweep s t a xs (fun q ys =>
      thinVertex s (t/v) q d (fun b j => F b (ys++[(v,j)]))) := by
  induction xs generalizing a F with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨r,c⟩ := z
    apply congrArg (thinVertex s (t/r) a c)
    funext p j
    exact ih p (fun b w => F b ((r,j)::w))

private theorem thin_sum {I : Type*} (idx : Finset I) (s t : K) (a : Fin 2) (xs : TaggedWord K)
    (F : I → Fin 2 → ThinWave K) :
    thinSweep s t a xs (fun q ys => ∑ i∈idx,F i q ys)=∑ i∈idx,thinSweep s t a xs (F i) := by
  classical
  induction idx using Finset.induction_on with
  | empty => simp [thin_zero]
  | insert i idx h ih =>
    simp only [Finset.sum_insert h]
    simpa only [one_mul,ih] using thin_linear s t 1 1 a xs (F i) (fun q ys => ∑ j∈idx,F j q ys)

theorem thinEntry_snoc (s t v : K) (a b d : Fin 2) (xs : TaggedWord K) (H : ThinWave K) :
    thinEntry s t a b H (xs++[(v,d)])=
    straight s (t/v) b.succ d.succ*thinEntry s t a b (fun ys => H (ys++[(v,d)])) xs+
    (if d=b then ∑ c : Fin 2,exchange s (t/v) c.succ b.succ*
      thinEntry s t a c (fun ys => H (ys++[(v,c)])) xs else 0) := by
  change thinSweep s t a (xs++[(v,d)]) _=_
  rw [thinSweep_snoc]
  let f (q : Fin 2) (ys : TaggedWord K) := if q=b then H (ys++[(v,d)]) else 0
  let g (c q : Fin 2) (ys : TaggedWord K) := if q=c then H (ys++[(v,c)]) else 0
  let L := straight s (t/v) b.succ d.succ
  let R (c : Fin 2) := exchange s (t/v) c.succ b.succ
  have localE (q : Fin 2) (ys : TaggedWord K) : thinVertex s (t/v) q d
      (fun h j => if h=b then H (ys++[(v,j)]) else 0)=L*f q ys+(if d=b then ∑ c,R c*g c q ys else 0) := by
    by_cases he : d=b <;> by_cases eq : q=b <;> simp [thinVertex,f,g,L,R,he,eq,mul_ite]
  simp_rw [localE]
  by_cases he : d=b
  · simp only [if_pos he]
    have J := thin_linear s t L 1 a xs f (fun q ys => ∑ c,R c*g c q ys)
    simp only [one_mul] at J
    rw [J,thin_sum]
    simp_rw [thin_mul]
    rfl
  · simp only [if_neg he,add_zero]
    exact thin_mul s t L a xs f

def siteColours (vs : List K) (ds : List (Fin 2)) : TaggedWord K := (vs.zip ds).reverse

theorem aux_entry_physical (s t : K) (a b : Fin 2) (vs : List K) (ds : List (Fin 2)) (H : ThinWave K)
    (len : ds.length=vs.length) (non : ∀ v∈vs,distinctWeight s (t/v)≠0) :
    vacuumFactor distinctWeight s t vs*auxEntry s t a b vs (fun cs => H (siteColours vs cs)) ds=
      thinEntry s t a b H (siteColours vs ds) := by
  induction vs generalizing b ds H with
  | nil =>
    have : ds=[] := List.length_eq_zero_iff.mp len
    subst ds
    simp [auxEntry,vacuumFactor,siteColours,thinEntry,thinSweep]
  | cons v vs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have e : ds.length=vs.length := by simpa using len
      have htv := non v List.mem_cons_self
      have hvs (z) (hz : z∈vs) := non z (List.mem_cons_of_mem _ hz)
      have sn (c : Fin 2) (cs : List (Fin 2)) : siteColours (v::vs) (c::cs)=siteColours vs cs++[(v,c)] := by simp [siteColours]
      rw [sn,thinEntry_snoc,auxEntry]
      simp_rw [sn]
      let V := vacuumFactor distinctWeight s t vs
      have fac : vacuumFactor distinctWeight s t (v::vs)=distinctWeight s (t/v)*V := rfl
      have cancel (A B C : K) (hc : C≠0) : (C*A)*(C⁻¹*B)=A*B := by field_simp
      rw [fac,cancel _ _ _ htv,mul_add]
      have term (j c : Fin 2) : V*auxEntry s t a j vs (fun cs => H (siteColours vs cs++[(v,c)])) ds=
          thinEntry s t a j (fun ys => H (ys++[(v,c)])) (siteColours vs ds) :=
        ih j ds (fun ys => H (ys++[(v,c)])) e hvs
      rw [mul_left_comm V,term]
      by_cases h : d=b
      · simp only [if_pos h,Finset.mul_sum]
        simp_rw [mul_left_comm V,term]
      · simp [h]

theorem thin_regular (s : K) (p q : Fin 2) (H : Fin 2 → Fin 2 → K) :
    thinVertex s 1 p q H=(1-s^6)*H q p := by
  by_cases e : p=q
  · subst q; simp [thinVertex,straight,exchange]
  · have ne := fun h : p.succ=q.succ => e (Fin.succ_inj.mp h)
    simp only [thinVertex,straight,exchange,if_neg ne,one_pow,sub_self,mul_zero,zero_mul,zero_add]
    split <;> rw [mul_one]

theorem thin_spectral_site (s v : K) (hv : v≠0) (d : Fin 2) (xs : TaggedWord K) (H : ThinWave K) :
    ∑ a : Fin 2,thinEntry s v a a H (xs++[(v,d)])=
      (1-s^6)*∑ c : Fin 2,thinEntry s v d c (fun ys => H (ys++[(v,c)])) xs := by
  have atSite (a : Fin 2) : thinEntry s v a a H (xs++[(v,d)])=
      if d=a then (1-s^6)*∑ c : Fin 2,thinEntry s v a c (fun ys => H (ys++[(v,c)])) xs else 0 := by
    change thinSweep s v a (xs++[(v,d)]) _=_
    rw [thinSweep_snoc,div_self hv]
    simp_rw [thin_regular]
    by_cases he : d=a
    · simp only [if_pos he]
      rw [thin_mul]
      congr 1
      change thinSweep s v a xs (fun q ys => H (ys++[(v,q)]))=
        ∑ c : Fin 2,thinSweep s v a xs (fun q ys => if q=c then H (ys++[(v,c)]) else 0)
      rw [←thin_sum]
      congr 1
      funext q ys
      simp
    · simp [he,thin_zero]
  simp_rw [atSite]
  simp

end Baxter.XYZ.Honeycomb.Bethe
