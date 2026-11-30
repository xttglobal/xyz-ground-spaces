/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPrimitivePaths

noncomputable section
namespace Baxter.XYZ.Honeycomb

/-- The linear ordering of a cut starts at site zero and ends immediately
before returning to site zero on the torus. -/
def cutWord {x : ℕ} [NeZero x] (v : BoundaryRow x) : List CarryColour :=
  List.ofFn (fun i => v (ZMod.finEquiv x i))

private theorem linear_carry {n : ℕ} (f g : Fin n → CarryColour) (a b : CarryColour)
    (p : CarryPath (List.ofFn f) (List.ofFn g) a b) :
    ∃ s : Fin (n+1) → CarryColour,s 0=a ∧ s (Fin.last n)=b ∧
      ∀ i,CarryStep (s i.castSucc) (f i) (g i) (s i.succ) := by
  induction n generalizing a with
  | zero =>
    simp only [List.ofFn_zero] at p
    cases p
    exact ⟨fun _ => b,rfl,rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ] at p
    cases p with
    | cons h q =>
      obtain ⟨s,h₀,h₁,hs⟩ := ih _ _ _ q
      refine ⟨Fin.cons a s,Fin.cons_zero _ _,?_,?_⟩
      · exact h₁
      · intro i
        induction i using Fin.cases with
        | zero => simpa [h₀] using h
        | succ i => exact hs i

theorem cutWord_filling {x : ℕ} [NeZero x] {v w : BoundaryRow x} (a : CarryColour)
    (p : CarryPath (cutWord v) (cutWord w) a a) : Nonempty (RowFilling v w) := by
  cases x with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change CarryPath (List.ofFn v) (List.ofFn w) a a at p
    obtain ⟨s,h₀,h₁,hs⟩ := linear_carry v w a a p
    let b : Fin (n+1) → CarryColour := fun i => s i.castSucc
    have next (i : Fin (n+1)) : b (i+1)=s i.succ := by
      induction i using Fin.lastCases with
      | last => simpa [b,h₀] using h₁.symm
      | cast j => rw [Fin.coeSucc_eq_succ]; rfl
    refine ⟨(fillingLoopEquiv v w).symm ⟨b,?_⟩⟩
    change ∀ i : Fin (n+1), CarryStep (b i) (v i) (w i) (b (i+1))
    intro i
    rw [next]
    exact hs i

theorem cutWord_length {x : ℕ} [NeZero x] (v : BoundaryRow x) : (cutWord v).length=x :=
  List.length_ofFn

theorem exists_cutWord {x : ℕ} [NeZero x] (r : List CarryColour) (h : r.length=x) :
    ∃ v : BoundaryRow x,cutWord v=r := by
  subst x
  exact ⟨fun i => r.get ((ZMod.finEquiv r.length).symm i),by simp [cutWord]⟩

theorem cutWord_injective {x : ℕ} [NeZero x] : Function.Injective (cutWord (x:=x)) := by
  intro v w h
  have he := List.ofFn_injective h
  funext i
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv x).surjective i
  exact congrFun he j

theorem transfer_pos_of_path {x : ℕ} [NeZero x] {v w : BoundaryRow x} (a : CarryColour)
    (p : CarryPath (cutWord v) (cutWord w) a a) : 0<colourTransfer x v w := by
  letI := cutWord_filling a p
  exact Nat.card_pos

/-- A closed row always has an outgoing physical filling. -/
theorem physical_row_successor {x : ℕ} [NeZero x] (v : BoundaryRow x) :
    ∃ w : BoundaryRow x,0<colourTransfer x v w := by
  obtain ⟨u,a,p⟩ := carry_self_successor (cutWord v)
  obtain ⟨w,hw⟩ := exists_cutWord u (p.length.symm.trans (cutWord_length v))
  exact ⟨w,transfer_pos_of_path a (hw ▸ p)⟩

theorem physical_swap_successor {x : ℕ} [NeZero x] (v w : BoundaryRow x)
    (r t : List CarryColour) (a b : CarryColour)
    (hv : cutWord v=r++a::b::t) (hw : cutWord w=r++b::a::t)
    (full : ∀ c : CarryColour,c∈cutWord v) :
    ∃ y : BoundaryRow x,0<colourTransfer x v y ∧ 0<colourTransfer x w y := by
  rw [hv] at full
  obtain ⟨q,d,pa,pb⟩ := carry_swap_successor r t a b full
  rw [←hv] at pa
  rw [←hw] at pb
  obtain ⟨y,hy⟩ := exists_cutWord q (pa.length.symm.trans (cutWord_length v))
  exact ⟨y,transfer_pos_of_path d (hy ▸ pa),transfer_pos_of_path d (hy ▸ pb)⟩

end Baxter.XYZ.Honeycomb

