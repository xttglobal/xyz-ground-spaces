/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourSectors
import Mathlib.Data.List.Perm.Basic

noncomputable section
namespace Baxter.XYZ.Honeycomb

private abbrev Bit := ZMod 2

private def pairBit (a b : Fin 3) : Bit := if b<a then 1 else 0

private def countBits (f : Fin 3 → Bit) (v : List (Fin 3)) : Bit := (v.map f).sum

private theorem count_permutation {u v : List (Fin 3)} (h : u.Perm v) (f : Fin 3 → Bit) :
    countBits f u=countBits f v := (h.map f).sum_eq

def inversionParity : List (Fin 3) → ZMod 2
  | [] => 0
  | a::v => countBits (pairBit a) v+inversionParity v

private theorem inversion_swap {a b : Fin 3} (hab : a≠b) (v : List (Fin 3)) :
    inversionParity (a::b::v)=1+inversionParity (b::a::v) := by
  have h := (by decide : ∀ a b : Fin 3,a≠b → pairBit a b=1+pairBit b a) a b hab
  simp only [inversionParity,countBits,List.map_cons,List.sum_cons,h]
  abel

private theorem inversion_snoc (b : Fin 3) (v : List (Fin 3)) :
    inversionParity (v++[b])=inversionParity v+countBits (fun t => pairBit t b) v := by
  induction v with
  | nil => simp [inversionParity,countBits]
  | cons a l ih => simp only [List.cons_append,inversionParity,ih,countBits,List.map_append,
      List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]; abel

private def readStrip (v : ℕ → Fin 3) (o : ℕ) : ℕ → List (Fin 3)
  | 0 => []
  | n+1 => v o::readStrip v (o+1) n

private def changes (v w : ℕ → Fin 3) (o : ℕ) : ℕ → Bit
  | 0 => 0
  | n+1 => (if v o=w o then 0 else 1)+changes v w (o+1) n

private theorem strip_parity (v w b : ℕ → Fin 3)
    (h : ∀ i,b i≠v i ∧ ((v i=w i ∧ b (i+1)=b i) ∨ (w i=b i ∧ b (i+1)=v i))) (o n : ℕ) :
    let V := readStrip v o n
    let W := readStrip w o n
    (b o::V).Perm (W++[b (o+n)]) ∧
      (n:Bit)+inversionParity (b o::V)=changes v w o n+inversionParity (W++[b (o+n)]) := by
  dsimp only
  induction n generalizing o with
  | zero => simp [readStrip,changes]
  | succ n ih =>
    obtain ⟨perm,eq⟩ := ih (o+1)
    have endp : o+(n+1)=(o+1)+n := by omega
    have hcount (c : Fin 3) := count_permutation perm (pairBit c)
    rcases h o with ⟨hne,⟨hs,ht⟩|⟨hs,ht⟩⟩
    · rw [ht] at perm eq hcount
      rw [readStrip,readStrip,List.cons_append,endp,←hs]
      refine ⟨(List.Perm.swap _ _ _).trans (perm.cons _),?_⟩
      rw [inversion_swap hne,changes,if_pos hs,zero_add,Nat.cast_succ]
      change (n:Bit)+1+(1+(countBits (pairBit (v o)) (b o::readStrip v (o+1) n)+
        inversionParity (b o::readStrip v (o+1) n))) = changes v w (o+1) n+
        (countBits (pairBit (v o)) (readStrip w (o+1) n++[b ((o+1)+n)])+
         inversionParity (readStrip w (o+1) n++[b ((o+1)+n)]))
      rw [hcount]
      exact (by decide : ∀ n a k d c : Bit,n+a=k+d → (n+1)+(1+(c+a))=k+(c+d)) _ _ _ _ _ eq
    · rw [ht] at perm eq hcount
      rw [readStrip,readStrip,List.cons_append,endp,hs]
      refine ⟨perm.cons _,?_⟩
      rw [changes,if_neg (show v o≠w o from hs.symm ▸ hne.symm),Nat.cast_succ,
        inversionParity,inversionParity,hcount]
      exact (by decide : ∀ n a k d c : Bit,n+a=k+d → (n+1)+(c+a)=(1+k)+(c+d)) _ _ _ _ _ eq

private theorem count_all (b : Fin 3) (v : List (Fin 3)) :
    countBits (pairBit b) v+countBits (fun c => pairBit c b) v+
      countBits (fun c => if c=b then 1 else 0) v=(v.length:Bit) := by
  induction v with
  | nil => simp [countBits]
  | cons a v ih =>
    have h := (by decide : ∀ a b : Fin 3, pairBit b a+pairBit a b+(if a=b then 1 else 0)=1) a b
    simp only [countBits,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ] at ih ⊢
    linear_combination ih+h

private theorem readStrip_length (v : ℕ → Fin 3) (o n : ℕ) : (readStrip v o n).length=n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => simp [readStrip,ih]

/-- The ordered vertical edge colours crossing a cut of a periodic strip. -/
def boundaryWord {x : ℕ} (v : BoundaryRow x) := readStrip (fun i => v (i:ZMod x)) 0 x

private theorem readStrip_sum (v : ℕ → Fin 3) (f : Fin 3 → Bit) (o n : ℕ) :
    ((readStrip v o n).map f).sum=∑ i : Fin n,f (v (o+i.val)) := by
  induction n generalizing o with
  | zero => simp [readStrip]
  | succ n ih =>
    rw [readStrip,List.map_cons,List.sum_cons,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show o+1+i.val=o+(i.val+1) by omega]

theorem boundary_occupation {x : ℕ} [NeZero x] (v : BoundaryRow x) (a : Fin 3) :
    ((boundaryWord v).map (fun t => if t=a then (1:Bit) else 0)).sum=(rowMultiplicity v a:Bit) := by
  rw [boundaryWord,readStrip_sum,rowMultiplicity,Nat.cast_sum]
  have hi (i : Fin x) : (i.val:ZMod x)=ZMod.finEquiv x i :=
    by
      cases x with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact ZMod.natCast_zmod_val (n:=n+1) i
  rw [←Equiv.sum_comp (ZMod.finEquiv x).toEquiv]
  simp [hi,Nat.cast_ite]

/-- The parity of exchanged vertices in a periodic row filling. -/
def exchangeParity {x : ℕ} (v w : BoundaryRow x) := changes (fun i => v (i:ZMod x)) (fun i => w (i:ZMod x)) 0 x

private theorem changes_fin (v w : ℕ → Fin 3) (o n : ℕ) :
    changes v w o n=∑ i : Fin n, if v (o+i.val)=w (o+i.val) then 0 else 1 := by
  induction n generalizing o with
  | zero => simp [changes]
  | succ n ih =>
    rw [changes,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have e : o+1+i.val=o+(i.val+1) := by omega
    by_cases h : v (o+(i.val+1))=w (o+(i.val+1)) <;> simp [e,h]

theorem exchangeParity_sum {x : ℕ} [NeZero x] (v w : BoundaryRow x) :
    exchangeParity v w=∑ i, if v i=w i then 0 else 1 := by
  rw [exchangeParity,changes_fin]
  have hi (i : Fin x) : (i.val:ZMod x)=ZMod.finEquiv x i :=
    by
      cases x with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact ZMod.natCast_zmod_val (n:=n+1) i
  simp only [Nat.zero_add,hi]
  exact Equiv.sum_comp (ZMod.finEquiv x).toEquiv (fun i => if v i=w i then (0:Bit) else 1)

/-- Each local tensor I−P contributes a minus sign on exchanging two
different colours. Around the cylinder its sign is an inversion change of
basis and a twist determined by the occupation of the initial auxiliary colour. -/
theorem strip_exchange_sign {x : ℕ} {v w : BoundaryRow x} (p : RowFilling v w) :
    exchangeParity v w = inversionParity (boundaryWord v)+inversionParity (boundaryWord w)+
      ((boundaryWord v).map (fun c => if c=p.val.2 0 then (1:ZMod 2) else 0)).sum := by
  let b := (fillingLoopEquiv v w p).val
  have h := strip_parity (fun i => v (i:ZMod x)) (fun i => w (i:ZMod x))
    (fun i => b (i:ZMod x)) (fun i => by
      simpa only [Nat.cast_succ] using (fillingLoopEquiv v w p).property (i:ZMod x)) 0 x
  dsimp only at h
  simp only [Nat.zero_add,Nat.cast_zero,ZMod.natCast_self] at h
  change (b 0::boundaryWord v).Perm (boundaryWord w++[b 0]) ∧
    (x:Bit)+inversionParity (b 0::boundaryWord v)=exchangeParity v w+inversionParity (boundaryWord w++[b 0]) at h
  obtain ⟨hp,he⟩ := h
  have perm := (hp.trans (List.perm_append_singleton _ _)).cons_inv
  rw [inversionParity,inversion_snoc,←count_permutation perm] at he
  have hc := count_all (b 0) (boundaryWord v)
  rw [show (boundaryWord v).length=x from readStrip_length _ _ _] at hc
  exact (by decide : ∀ n l a k d r e : Bit, n+(l+a)=k+(d+r) → l+r+e=n → k=a+d+e)
    _ _ _ _ _ _ _ he hc

end Baxter.XYZ.Honeycomb
