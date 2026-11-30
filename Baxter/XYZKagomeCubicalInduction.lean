/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechCellGrading

/-! Lifting in the increasing filtration by the number of cubical
overlaps. The coefficient submodules may vary from cell to cell. -/
noncomputable section
namespace Baxter.XYZ.Cech

inductive CubicalFacet : SpinCell → SpinCell → Prop
  | head (b : Bool) (t : SpinCell) : CubicalFacet (some b :: t) (none :: t)
  | tail (a : Option Bool) {t u : SpinCell} (h : CubicalFacet t u) : CubicalFacet (a :: t) (a :: u)

theorem CubicalFacet.length {c t} (h : CubicalFacet t c) : t.length=c.length := by
  induction h with
  | head => rfl
  | tail _ _ ih => simp [ih]

theorem CubicalFacet.count {c t} (h : CubicalFacet t c) : t.count none+1=c.count none := by
  induction h with
  | head => simp
  | tail a _ ih => cases a <;> simp [ih]

variable {T : Type*} [AddCommGroup T]

theorem cellBoundary_hom {U : Type*} [AddCommGroup U] (g : T →+ U) (f : SpinCell → T) (c : SpinCell) :
    cellBoundary (fun t => g (f t)) c=g (cellBoundary f c) := by
  induction c generalizing f with
  | nil => exact (map_zero g).symm
  | cons a c ih =>
    cases a with
    | some b => exact ih _
    | none => simp only [cellBoundary,map_sub,ih]

theorem cellBoundary_add (f g : SpinCell → T) (c : SpinCell) :
    cellBoundary (f+g) c=cellBoundary f c+cellBoundary g c := by
  induction c generalizing f g with
  | nil => simp [cellBoundary]
  | cons a c ih =>
    cases a with
    | some b => exact ih _ _
    | none =>
      change (f _+g _)-(f _+g _)-cellBoundary ((fun t => f (none::t))+(fun t => g (none::t))) c=
        (_-_-_)+(_-_-_)
      rw [ih]
      abel

theorem cellBoundary_sub (f g : SpinCell → T) (c : SpinCell) :
    cellBoundary (f-g) c=cellBoundary f c-cellBoundary g c := by
  have h := cellBoundary_add (f-g) g c
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem cellBoundary_square (f : SpinCell → T) (c : SpinCell) :
    cellBoundary (cellBoundary f) c=0 := by
  induction c generalizing f with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | some b => exact ih (fun t => f (some b::t))
    | none =>
      change cellBoundary (fun t => f (some true::t)) c-cellBoundary (fun t => f (some false::t)) c-
        cellBoundary ((fun t => f (some true::t))-(fun t => f (some false::t))-cellBoundary (fun t => f (none::t))) c=0
      rw [cellBoundary_sub,cellBoundary_sub,ih]
      abel

theorem cellBoundary_congr (f g : SpinCell → T) (c : SpinCell) (h : ∀ t,CubicalFacet t c → f t=g t) :
    cellBoundary f c=cellBoundary g c := by
  induction c generalizing f g with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | some b => exact ih _ _ (fun t ht => h _ (.tail _ ht))
    | none =>
      simp only [cellBoundary,h _ (.head true c),h _ (.head false c)]
      rw [ih _ _ (fun t ht => h _ (.tail _ ht))]

theorem cellBoundary_zero (c : SpinCell) : cellBoundary (fun _ => (0:T)) c=0 := by
  induction c with
  | nil => rfl
  | cons a c ih => cases a <;> simp [cellBoundary,ih]

variable [Module ℂ T]

theorem cellBoundary_mem (K : Submodule ℂ T) (f : SpinCell → T) (c : SpinCell)
    (h : ∀ t,CubicalFacet t c → f t∈K) : cellBoundary f c∈K := by
  induction c generalizing f with
  | nil => exact K.zero_mem
  | cons a c ih =>
    cases a with
    | some b => exact ih _ (fun t ht => h _ (.tail _ ht))
    | none =>
      exact K.sub_mem (K.sub_mem (h _ (.head true c)) (h _ (.head false c))) (ih _ (fun t ht => h _ (.tail _ ht)))

def cubicalTotal (D S : T →ₗ[ℂ] T) (v : SpinCell → T) (c : SpinCell) := D (v c)+S (cellBoundary v c)

theorem cubicalTotal_square (D S : T →ₗ[ℂ] T) (sq : ∀ v,D (D v)=0) (anti : ∀ v,D (S v) = -S (D v))
    (v : SpinCell → T) (c : SpinCell) : cubicalTotal D S (cubicalTotal D S v) c=0 := by
  change D (D (v c)+S (cellBoundary v c))+S (cellBoundary ((fun t => D (v t))+(fun t => S (cellBoundary v t))) c)=0
  rw [cellBoundary_add,show cellBoundary (fun t => D (v t)) c=D (cellBoundary v c) from cellBoundary_hom D.toAddMonoidHom v c,
    show cellBoundary (fun t => S (cellBoundary v t)) c=S (cellBoundary (cellBoundary v) c) from cellBoundary_hom S.toAddMonoidHom _ c,
    cellBoundary_square,map_add,sq,anti,map_zero,add_zero,zero_add,neg_add_cancel]

theorem cubicalTotal_add (D S : T →ₗ[ℂ] T) (v w : SpinCell → T) (c : SpinCell) :
    cubicalTotal D S (v+w) c=cubicalTotal D S v c+cubicalTotal D S w c := by
  simp only [cubicalTotal,Pi.add_apply,cellBoundary_add,map_add]
  abel

theorem cubicalTotal_sub (D S : T →ₗ[ℂ] T) (v w : SpinCell → T) (c : SpinCell) :
    cubicalTotal D S (v-w) c=cubicalTotal D S v c-cubicalTotal D S w c := by
  simp only [cubicalTotal,Pi.sub_apply,cellBoundary_sub,map_sub]
  abel

/-- Every closed regular cochain in the augmented refinement square
has a regular primitive, when the corresponding square on each cell is exact. -/
theorem cubical_regular_primitive (n : ℕ) (D S : T →ₗ[ℂ] T) (sq : ∀ v,D (D v)=0) (anti : ∀ v,D (S v) = -S (D v))
    (K : SpinCell → Submodule ℂ T) (monotone : ∀ {c t},CubicalFacet t c → c.length=n → K t≤K c)
    (stable : ∀ c,c.length=n → ∀ a∈K c,D a∈K c ∧ S a∈K c)
    (exactAt : ∀ c,c.length=n → ∀ a∈K c,D a=0 → ∃ b∈K c,D b=a)
    (v : SpinCell → T) (hv : ∀ c,c.length=n → v c∈K c) (closed : ∀ c,c.length=n → cubicalTotal D S v c=0) :
    ∃ a : SpinCell → T,(∀ c,c.length=n → a c∈K c) ∧ ∀ c,c.length=n → cubicalTotal D S a c=v c := by
  classical
  let L := cubicalTotal D S
  have reg {a : SpinCell → T} (ha : ∀ c,c.length=n → a c∈K c) (c) (hc : c.length=n) : L a c∈K c :=
    (K c).add_mem ((stable _ hc _ (ha _ hc)).1) ((stable _ hc _ (cellBoundary_mem (K c) a c
      (fun t ht => monotone ht hc (ha t (ht.length.trans hc))))).2)
  have stage (q : ℕ) : ∃ a : SpinCell → T,(∀ c,c.length=n → a c∈K c) ∧
      ∀ c,c.length=n → c.count none<q → L a c=v c := by
    induction q with
    | zero => exact ⟨0,fun c _ => (K c).zero_mem,fun _ _ h => by omega⟩
    | succ q ih =>
      obtain ⟨a,ha,he⟩ := ih
      let r := v-L a
      have hr (c) (hc : c.length=n) : r c∈K c := (K c).sub_mem (hv _ hc) (reg ha c hc)
      have step (c) (hc : c.length=n ∧ c.count none=q) : ∃ b∈K c,D b=r c := by
        apply exactAt c hc.1 _ (hr c hc.1)
        have eq : cellBoundary r c=0 := (cellBoundary_congr r 0 c (fun t ht => by
          change v t-L a t=0
          rw [he t (ht.length.trans hc.1) (by have := ht.count; omega),sub_self])).trans (cellBoundary_zero c)
        have e : L r c=0 := by
          rw [show L r c=L v c-L (L a) c from cubicalTotal_sub _ _ _ _ _,show L v c=0 from closed c hc.1,show L (L a) c=0 from cubicalTotal_square D S sq anti _ _,sub_self]
        simpa [L,cubicalTotal,eq] using e
      let b (c : SpinCell) := if h : c.length=n ∧ c.count none=q then (step c h).choose else 0
      refine ⟨a+b,fun c hc => (K c).add_mem (ha _ hc) (by
        dsimp only [b]; split_ifs with h
        · exact (step c h).choose_spec.1
        · exact (K c).zero_mem),?_⟩
      intro c hc hq
      have eb : cellBoundary b c=0 := (cellBoundary_congr b 0 c (fun t ht => by
        have ne : ¬(t.length=n ∧ t.count none=q) := by have := ht.count; omega
        simp [b,ne])).trans (cellBoundary_zero c)
      rw [show L (a+b) c=L a c+L b c from cubicalTotal_add _ _ _ _ _]
      change L a c+(D (b c)+S (cellBoundary b c))=v c
      rw [eb,map_zero,add_zero]
      by_cases h : c.count none=q
      · have H := (step c ⟨hc,h⟩).choose_spec.2
        change D _=v c-L a c at H
        rw [show b c=(step c ⟨hc,h⟩).choose from dif_pos ⟨hc,h⟩,H,add_sub_cancel]
      · have hn : ¬ (c.length=n ∧ c.count none=q) := fun U => h U.2
        rw [show b c=0 from dif_neg hn,map_zero,add_zero,he c hc (by omega)]
  obtain ⟨a,ha,H⟩ := stage (n+1)
  exact ⟨a,ha,fun c hc => H c hc (by have := List.count_le_length (a:=none) (l:=c); omega)⟩

end Baxter.XYZ.Cech
