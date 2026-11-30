/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNonzeroSweep

/-! The crystal coefficient of the balanced nested wave. On a block 01 or
012 the outgoing carry is the last colour and every quantum colour shifts
one place to the right, including the incoming carry. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

private def Slide {d : ℕ} (K : Type*) [Field K] (p : List (Fin (d+2))) (e : Fin (d+2)) : Prop :=
  ∀ (X : ℕ → K), (∀ k,X k≠0) → ∀ k a tail F, ∃ h : K,h≠0 ∧
    normSweep 0 X k a (p++e::tail) F =
      h*normSweep 0 X (k+p.length+1) e tail (fun b ds => F b (a::(p++ds)))

private theorem slide01 {d : ℕ} : Slide (d:=d) K [0] 1 := by
  intro X hx k a tail F
  refine ⟨X k,hx k,?_⟩
  have ne : (0 : Fin (d+2))≠1 := Fin.zero_ne_one
  have lt : (0 : Fin (d+2))<1 := Fin.zero_lt_one
  by_cases ha : a=0
  · subst a
    simp [normSweep,normStraight,normExchange,ne,lt,Nat.add_assoc]
  · have hn : ¬a<1 := by
      intro h
      apply ha
      apply Fin.ext
      change a.val<1 at h
      change a.val=0
      omega
    have hn' : ¬a<0 := by omega
    simp [normSweep,normStraight,normExchange,ha,ne,lt,hn,hn',Nat.add_assoc]

private theorem slide012 : Slide (d:=1) K [0,1] 2 := by
  intro X hx k a tail F
  obtain ⟨h,hn,H⟩ := slide01 (K:=K) (d:=1) X hx k a (2::tail) F
  refine ⟨h,hn,?_⟩
  simpa (config := {decide := true}) [normSweep,normStraight,normExchange,Nat.add_assoc] using H

private theorem slide_append {d : ℕ} {p q : List (Fin (d+2))} {e f : Fin (d+2)}
    (hp : Slide K p e) (hq : Slide K q f) : Slide K (p++e::q) f := by
  intro X hx k a tail F
  obtain ⟨g,hg,G⟩ := hp X hx k a (q++f::tail) F
  obtain ⟨h,hh,H⟩ := hq X hx (k+p.length+1) e tail (fun b ds => F b (a::(p++ds)))
  refine ⟨g*h,mul_ne_zero hg hh,?_⟩
  simp only [List.append_assoc,List.cons_append] at G H ⊢
  rw [G,H,mul_assoc]
  simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem sweep_zero_prefix {d : ℕ} (X : ℕ → K) (hx : ∀ k,X k≠0)
    (k n : ℕ) (tail : List (Fin (d+2))) (F) :
    ∃ h : K,h≠0 ∧ normSweep 0 X k 0 (List.replicate n 0 ++tail) F=
      h*normSweep 0 X (k+n) 0 tail (fun b ds => F b (List.replicate n 0++ds)) := by
  induction n generalizing k F with
  | zero => exact ⟨1,one_ne_zero,by simp⟩
  | succ n ih =>
    obtain ⟨h,hn,H⟩ := ih (k+1) (fun b ds => F b (0::ds))
    refine ⟨X k*h,mul_ne_zero (hx k) hn,?_⟩
    simp [List.replicate_succ,normSweep,normStraight,normExchange,H,mul_assoc,
      show k+1+n=k+(n+1) by omega]

private theorem sweep_zero_tail {d : ℕ} (X : ℕ → K) (k n : ℕ) (a : Fin (d+2))
    (F : Fin (d+2) → List (Fin (d+2)) → K) (hF : ∀ cs,F 0 cs=0) :
    normSweep 0 X k a (List.replicate n 0) F=(-1)^n*F a (List.replicate n 0) := by
  induction n generalizing k a F with
  | zero => simp [normSweep]
  | succ n ih =>
    rw [List.replicate_succ,normSweep,ih _ _ _ (fun ds => hF (0::ds)),
      ih _ _ _ (fun ds => hF (a::ds)),hF,mul_zero,mul_zero,add_zero]
    by_cases ha : a=0
    · simp [ha,hF]
    · simp [normStraight,ha,pow_succ]

private theorem padded_step {d : ℕ} {p : List (Fin (d+2))} {e : Fin (d+2)}
    (S : Slide K p e) (X : ℕ → K) (hx : ∀ k,X k≠0) (z t : ℕ)
    (F : Fin (d+2) → List (Fin (d+2)) → K) (hF : ∀ cs,F 0 cs=0)
    (good : F e (List.replicate (z+1) 0 ++ p ++ List.replicate t 0)≠0) :
    normSweep 0 X 0 0 (List.replicate z 0 ++ (p++e::List.replicate t 0)) F≠0 := by
  obtain ⟨g,hg,G⟩ := sweep_zero_prefix X hx 0 z (p++e::List.replicate t 0) F
  obtain ⟨h,hh,H⟩ := S X hx (0+z) 0 (List.replicate t 0) (fun b ds => F b (List.replicate z 0++ds))
  rw [G,H,sweep_zero_tail X _ t e (fun b ds => F b (List.replicate z 0 ++ 0::(p++ds))) (fun _ => hF _)]
  apply mul_ne_zero hg (mul_ne_zero hh (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_))
  simpa only [List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append] using good

def crystalWord : ℕ → List (Fin 3)
  | 0 => []
  | n+1 => 0::1::2::crystalWord n

def crystalInnerWord : ℕ → List (Fin 2)
  | 0 => []
  | n+1 => 0::1::crystalInnerWord n

private theorem crystal_snoc (n : ℕ) : crystalWord (n+1)=crystalWord n++[0,1,2] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [crystalWord,List.cons_append] using congrArg (fun l => 0::1::2::l) ih

private theorem inner_snoc (n : ℕ) : crystalInnerWord (n+1)=crystalInnerWord n++[0,1] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [crystalInnerWord,List.cons_append] using congrArg (fun l => 0::1::l) ih

private theorem slide_outer (m : ℕ) {p : List (Fin 3)} {e : Fin 3} (S : Slide K p e) :
    Slide K (crystalWord m++p) e := by
  induction m with
  | zero => exact S
  | succ m ih => exact slide_append slide012 ih

private theorem slide_inner (m : ℕ) : Slide K (crystalInnerWord m++[0]) (1:Fin 2) := by
  induction m with
  | zero => exact slide01
  | succ m ih => exact slide_append (p:=[0]) (e:=1) (q:=crystalInnerWord m++[0]) slide01 ih

theorem normInner_crystal (tags : ℕ → K) (ht : ∀ k,tags k≠0) (ys : List K)
    (hy : ∀ y∈ys,y≠0) (z t : ℕ) :
    normInner 0 tags ys (List.replicate z 0++crystalInnerWord ys.length++List.replicate t 0)≠0 := by
  induction ys generalizing z t with
  | nil => simp [normInner,normVac,crystalInnerWord,List.mem_replicate]
  | cons y ys ih =>
    let F (b : Fin 2) (ds : List (Fin 2)) := if b=1 then normInner 0 tags ys ds else 0
    have good := ih (fun u hu => hy u (List.mem_cons_of_mem _ hu)) (z+1) (t+1)
    have h := padded_step (slide_inner ys.length) (fun k => y/tags k)
      (fun k => div_ne_zero (hy y List.mem_cons_self) (ht k)) z t F
      (fun _ => by simp [F]) (by simpa [F,List.append_assoc,List.replicate_succ] using good)
    simpa only [normInner,List.length_cons,inner_snoc,List.append_assoc,List.cons_append,List.nil_append,F] using h

theorem normOuter_crystal (m : ℕ) (xs : List K) (hn : xs.length=2*m)
    (hx : ∀ x∈xs,x≠0) (F : List (Fin 2) → K) (bs : List (Fin 2)) (z t : ℕ)
    (hF : F (crystalInnerWord m++bs)≠0) :
    normOuter 0 F xs bs (List.replicate z 0++crystalWord m++List.replicate t 0)≠0 := by
  induction m generalizing xs bs z t with
  | zero =>
    have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [e,normOuter,normVac,crystalWord,crystalInnerWord,List.mem_replicate] using hF
  | succ m ih =>
    obtain ⟨x,y,vs,rfl⟩ : ∃ x y vs,xs=x::y::vs := by
      cases xs with
      | nil => simp at hn
      | cons x xs =>
        cases xs with
        | nil => simp at hn; omega
        | cons y ys => exact ⟨_,_,_,rfl⟩
    have recur := ih vs (by simp at hn; omega)
      (fun v hv => hx v (by simp [hv])) (0::1::bs) (z+2) (t+1)
      (by simpa [inner_snoc,List.append_assoc] using hF)
    let G (b : Fin 3) (ds : List (Fin 3)) : K := Fin.cases 0 (fun j => normOuter 0 F vs (j::1::bs) ds) b
    have g1 (ds) : G 1 ds=normOuter 0 F vs (0::1::bs) ds := by
      change Fin.cases (motive:=fun _ => K) 0 _ (Fin.succ 0)=_
      rw [Fin.cases_succ]
    have ystep := padded_step (slide_outer m (slide01 (d:=1))) (fun _ => y)
      (fun _ => hx y (by simp)) (z+1) t G (fun _ => rfl)
      (by simpa [g1,List.append_assoc,List.replicate_succ] using recur)
    let H (b : Fin 3) (ds : List (Fin 3)) : K := Fin.cases 0 (fun j => normOuter 0 F (y::vs) (j::bs) ds) b
    have h2 (ds) : H 2 ds=normOuter 0 F (y::vs) (1::bs) ds := by
      change Fin.cases (motive:=fun _ => K) 0 _ (Fin.succ 1)=_
      rw [Fin.cases_succ]
    have xstep := padded_step (slide_outer m slide012) (fun _ => x)
      (fun _ => hx x (by simp)) z t H (fun _ => rfl)
      (by simpa [h2,G,normOuter,List.append_assoc] using ystep)
    simpa only [normOuter,crystal_snoc,H,List.append_assoc,List.cons_append,List.nil_append] using xstep

/-- Exact all-width crystal witness, for arbitrary nonzero outer and inner phases. -/
theorem normNested_crystal (m : ℕ) (xs ys : List K) (hxlen : xs.length=2*m) (hylen : ys.length=m)
    (hx : ∀ x∈xs,x≠0) (hy : ∀ y∈ys,y≠0) : normNested 0 xs ys (crystalWord m)≠0 := by
  have tags (k : ℕ) : xs.reverse[k]?.getD 1≠0 := by
    by_cases h : k<xs.reverse.length
    · rw [List.getElem?_eq_getElem h,Option.getD_some]
      exact hx _ (List.mem_reverse.mp (List.getElem_mem h))
    · simp [List.getElem?_eq_none (by omega : xs.reverse.length≤k)]
  have inner := normInner_crystal _ tags ys hy 0 0
  simpa only [normNested,List.replicate_zero,List.nil_append,List.append_nil] using
    normOuter_crystal m xs hxlen hx (normInner 0 _ ys) [] 0 0 (by simpa [hylen] using inner)

end Baxter.XYZ.Honeycomb.Bethe
