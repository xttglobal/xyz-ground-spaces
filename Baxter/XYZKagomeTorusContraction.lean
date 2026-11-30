/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCubicalInduction

/-! On the common Laurent torus every cubical component has the same
coefficient ring. An explicit prism contracts the extra cubical cover
to its finite vertex, compatibly with the exterior Koszul differential. -/
noncomputable section
namespace Baxter.XYZ.Cech
variable {T : Type*} [AddCommGroup T]

def finitePrism : (SpinCell → T) → SpinCell → T
  | _,[] => 0
  | _,none::_ => 0
  | f,some false::c => finitePrism (fun t => f (some false::t)) c
  | f,some true::c => f (none::c)+finitePrism (fun t => f (some false::t)) c

def vertexPull (a : ℕ → T) (c : SpinCell) : T := if none∈c then 0 else a c.length

theorem finitePrism_hom {U : Type*} [AddCommGroup U] (g : T →+ U) (f : SpinCell → T) (c : SpinCell) :
    finitePrism (fun t => g (f t)) c=g (finitePrism f c) := by
  induction c generalizing f with
  | nil => exact (map_zero g).symm
  | cons a c ih =>
    cases a with
    | none => exact (map_zero g).symm
    | some b => cases b <;> simp [finitePrism,ih]

theorem finitePrism_add (f g : SpinCell → T) (c : SpinCell) :
    finitePrism (f+g) c=finitePrism f c+finitePrism g c := by
  induction c generalizing f g with
  | nil => simp [finitePrism]
  | cons a c ih =>
    cases a with
    | none => simp [finitePrism]
    | some b =>
      let f₀ := fun t => f (some false::t)
      let g₀ := fun t => g (some false::t)
      cases b
      · exact ih f₀ g₀
      · change (f (none::c)+g (none::c))+finitePrism (f₀+g₀) c=_
        rw [ih]; change _=(_+_)+(_+_); abel

theorem finitePrism_congr (f g : SpinCell → T) (c : SpinCell)
    (h : ∀ t,t.length=c.length → f t=g t) : finitePrism f c=finitePrism g c := by
  induction c generalizing f g with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | none => rfl
    | some b =>
      have A := ih (fun t => f (some false::t)) (fun t => g (some false::t)) (fun t ht => h _ (by simp [ht]))
      cases b <;> simp [finitePrism,A,h (none::c) (by simp)]

theorem finitePrism_zero (c : SpinCell) : finitePrism (0 : SpinCell → T) c=0 := by
  induction c with
  | nil => rfl
  | cons a c ih => cases a with
    | none => rfl
    | some b =>
      change finitePrism (fun _ : SpinCell => (0:T)) c=0 at ih
      cases b <;> simp [finitePrism,ih]

theorem vertexPull_closed (a : ℕ → T) (c : SpinCell) : cellBoundary (vertexPull a) c=0 := by
  induction c generalizing a with
  | nil => rfl
  | cons b c ih =>
    cases b with
    | some v =>
      have eq : (fun t => vertexPull a (some v::t))=vertexPull (fun i => a (i+1)) := by
        funext t; simp [vertexPull]
      change cellBoundary (fun t => vertexPull a (some v::t)) c=0
      rw [eq]; exact ih _
    | none =>
      change vertexPull a (some true::c)-vertexPull a (some false::c)-cellBoundary (fun t => vertexPull a (none::t)) c=0
      simp [vertexPull,cellBoundary_zero]

theorem finitePrism_d (f : SpinCell → T) (c : SpinCell) :
    cellBoundary (finitePrism f) c+finitePrism (cellBoundary f) c=
      f c-vertexPull (fun n => f (List.replicate n (some false))) c := by
  induction c generalizing f with
  | nil => simp [finitePrism,cellBoundary,vertexPull]
  | cons b c ih =>
    let f₀ := fun t => f (some false::t)
    let f₁ := fun t => f (some true::t)
    let f₂ := fun t => f (none::t)
    have h := ih f₀
    cases b with
    | none =>
      change (f₂ c+finitePrism f₀ c)-finitePrism f₀ c-cellBoundary 0 c+0=_
      rw [show cellBoundary (0 : SpinCell → T) c=0 from cellBoundary_zero c]
      simp [vertexPull,f₂]
    | some b =>
      have vp : vertexPull (fun n => f (List.replicate n (some false))) (some b::c)=
          vertexPull (fun n => f₀ (List.replicate n (some false))) c := by simp [vertexPull,f₀,List.replicate_succ]
      rw [vp]
      cases b
      · exact h
      · change cellBoundary (f₂+finitePrism f₀) c+
          ((f₁ c-f₀ c-cellBoundary f₂ c)+finitePrism (cellBoundary f₀) c)=_
        rw [cellBoundary_add]
        change _=f₁ c-_
        rw [sub_eq_iff_eq_add.mp h.symm]
        abel

variable [Module ℂ T]

/-- A primitive at the all-finite vertex gives a primitive on the whole
cubical common torus for any closed total cycle with constant coefficients. -/
theorem torus_primitive_of_vertex (D S : T →ₗ[ℂ] T) (anti : ∀ a,D (S a) = -S (D a))
    (invol : ∀ a,S (S a)=a) (n : ℕ) (v : SpinCell → T) (closed : ∀ c,c.length=n → cubicalTotal D S v c=0)
    (a : T) (ha : D a=v (List.replicate n (some false))) :
    ∃ w : SpinCell → T,∀ c,c.length=n → cubicalTotal D S w c=v c := by
  let w := fun c => S (finitePrism v c)
  refine ⟨w+vertexPull (fun _ => a),fun c hc => ?_⟩
  have zero : finitePrism (cubicalTotal D S v) c=0 :=
    (finitePrism_congr _ 0 c (fun t ht => closed t (ht.trans hc))).trans (finitePrism_zero c)
  change finitePrism ((fun t => D (v t))+(fun t => S (cellBoundary v t))) c=0 at zero
  rw [finitePrism_add] at zero
  change finitePrism (fun t => D.toAddMonoidHom (v t)) c+finitePrism (fun t => S.toAddMonoidHom (cellBoundary v t)) c=0 at zero
  rw [finitePrism_hom,finitePrism_hom] at zero
  let H := congrArg S zero
  change S (D (finitePrism v c)+S (finitePrism (cellBoundary v) c))=S 0 at H
  rw [map_add,invol,map_zero] at H
  have dia := finitePrism_d v c
  rw [cubicalTotal_add]
  change D (S (finitePrism v c))+S (cellBoundary (fun t => S (finitePrism v t)) c)+
    (D (vertexPull (fun _ => a) c)+S (cellBoundary (vertexPull (fun _ => a)) c))=_
  have sh : cellBoundary (fun t => S (finitePrism v t)) c=S (cellBoundary (finitePrism v) c) :=
    cellBoundary_hom S.toAddMonoidHom _ _
  rw [anti,sh,invol,vertexPull_closed,map_zero,add_zero]
  have E : D (vertexPull (fun _ => a) c)=vertexPull (fun m => v (List.replicate m (some false))) c := by
    by_cases h : none∈c <;> simp [vertexPull,h,hc,ha]
  rw [E]
  rw [←(eq_neg_of_add_eq_zero_right H),sub_eq_iff_eq_add.mp dia.symm]
  abel

end Baxter.XYZ.Cech
