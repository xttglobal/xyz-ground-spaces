/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheBraid
import Baxter.XYZColourBetheAuxiliary
import Baxter.XYZColourBetheNestedEigen

/-! Reordering outer creation strings with their nested two-colour
coefficients. The inhomogeneous wave is read from the far end of the row. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

theorem nested_cov (s : K) (vs ws : List K) : thinCov s (nestedWave s vs ws) := by
  induction ws with
  | nil => exact thinSeed_cov s vs
  | cons w ws ih => exact thinEntry_cov s w 0 1 _ ih

def taggedTensor (s : K) (n : ℕ) : List K → ThinWave K → Wave K
  | [],H => H [] • seed n
  | v::vs,H => ∑ a : Fin 2,create s v a (taggedTensor s n vs (fun tail => H (tail++[(v,a)])))

def taggedColours (vs : List K) (cs : List (Fin 2)) : TaggedWord K := (vs.zip cs).reverse

theorem tagged_tensorWord (s : K) (n : ℕ) (vs : List K) (H : ThinWave K) :
    taggedTensor s n vs H=tensorWord s n vs (fun cs => H (taggedColours vs cs)) := by
  induction vs generalizing H with
  | nil => rfl
  | cons v vs ih =>
    rw [taggedTensor,tensorWord_cons]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]
    simp [taggedColours]

private theorem tagged_linear (s : K) (n : ℕ) (vs : List K) (l r : K) (F G : ThinWave K) :
    taggedTensor s n vs (fun xs => l*F xs+r*G xs)=l • taggedTensor s n vs F+r • taggedTensor s n vs G := by
  induction vs generalizing F G with
  | nil => simp only [taggedTensor,add_smul,smul_smul]
  | cons v vs ih => simp only [taggedTensor,ih,map_add,map_smul,Finset.sum_add_distrib,Finset.smul_sum]

private theorem tagged_scale (s : K) (n : ℕ) (vs : List K) (l : K) (F : ThinWave K) :
    taggedTensor s n vs (fun xs => l*F xs)=l • taggedTensor s n vs F := by
  simpa only [zero_mul,add_zero,zero_smul] using tagged_linear s n vs l 0 F F

theorem tagged_swap (s : K) (n : ℕ) (v w : K) (hv : v≠0) (hw : w≠0)
    (vs : List K) (H : ThinWave K) (cov : thinCov s H) :
    equalWeight s (v/w) • taggedTensor s n (v::w::vs) H=equalWeight s (v/w) • taggedTensor s n (w::v::vs) H := by
  let x := v/w
  let E := equalWeight s x
  let L (a b : Fin 2) := straight s x a.succ b.succ
  let R (a b : Fin 2) := exchange s x a.succ b.succ
  let X (a b : Fin 2) := taggedTensor s n vs (fun tail => H (tail++[(w,b),(v,a)]))
  let Y (a b : Fin 2) := taggedTensor s n vs (fun tail => H (tail++[(v,b),(w,a)]))
  have coeff (a b : Fin 2) : E • Y b a=L a b • X a b+R a b • X b a := by
    rw [←tagged_linear,←tagged_scale]
    congr 1
    funext tail
    exact (cov tail [] v w hv a b).symm
  have swap (a b : Fin 2) : E • create s v a (create s w b (X a b))=
      L a b • create s w b (create s v a (X a b))+R b a • create s w a (create s v b (X a b)) :=
    congrArg (fun T : Module.End K (Wave K) => T (X a b)) (create_exchange s v w hw a b)
  have lhs : taggedTensor s n (v::w::vs) H=∑ a : Fin 2,∑ b : Fin 2,create s v a (create s w b (X a b)) := by
    simp only [taggedTensor,map_sum,X,List.append_assoc,List.cons_append,List.nil_append]
  have rhs : taggedTensor s n (w::v::vs) H=∑ b : Fin 2,∑ a : Fin 2,create s w b (create s v a (Y b a)) := by
    simp only [taggedTensor,map_sum,Y,List.append_assoc,List.cons_append,List.nil_append]
  change E • _=E • _
  rw [lhs,rhs]
  simp only [Finset.smul_sum]
  simp_rw [swap]
  have step (a b : Fin 2) : E • create s w b (create s v a (Y b a))=
      L a b • create s w b (create s v a (X a b))+R a b • create s w b (create s v a (X b a)) := by
    rw [←map_smul,←map_smul,coeff,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp_rw [step]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

private theorem cov_snoc (s : K) {H : ThinWave K} (h : thinCov s H) (z : K × Fin 2) :
    thinCov s (fun xs => H (xs++[z])) := by
  intro pre post v w hv a b
  simpa only [List.append_assoc,List.cons_append] using h pre (post++[z]) v w hv a b

theorem tagged_perm (s : K) (n : ℕ) {vs qs : List K} (p : vs.Perm qs)
    (H : ThinWave K) (cov : thinCov s H) (S : Set K) (mem : ∀ v∈vs,v∈S) (nz : ∀ v∈S,v≠0)
    (avoid : ∀ v∈S,∀ w∈S,v≠w → equalWeight s (v/w)≠0) :
    taggedTensor s n vs H=taggedTensor s n qs H := by
  induction p generalizing H with
  | nil => rfl
  | cons v p ih =>
    simp only [taggedTensor]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih _ (cov_snoc s cov (v,a)) (fun u h => mem u (List.mem_cons_of_mem _ h))]
  | swap v w vs =>
    by_cases h : w=v
    · subst w; rfl
    · have hw := mem w List.mem_cons_self
      have hv := mem v (List.mem_cons_of_mem _ List.mem_cons_self)
      exact (smul_right_injective _ (avoid w hw v hv h)) (tagged_swap s n w v (nz w hw) (nz v hv) vs H cov)
  | trans p q ih jh =>
    exact (ih H cov mem).trans (jh H cov (fun v hv => mem v (p.mem_iff.mpr hv)))

end Baxter.XYZ.Honeycomb.Bethe
