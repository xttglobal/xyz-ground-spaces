/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheMoments
import Mathlib.LinearAlgebra.Lagrange

/-! Terminal-label weights are linear and local to the packet. Polynomial
interpolation recovers every such weight from its spectator moments. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K : Type*} [Field K]

private theorem orderA_lin (s : K) (n : ℕ) (u l r : K) (h g : K → K) (xs : Rapidities K) :
    orderA s n (fun z => l*h z+r*g z) u xs=l • orderA s n h u xs+r • orderA s n g u xs := by
  induction xs generalizing u with
  | nil => simp only [orderA,add_mul,add_smul,smul_smul]; module
  | cons v xs ih =>
    obtain ⟨v,b⟩ := v
    simp only [orderA,ih,map_add,map_smul]
    module

private theorem orderD_lin (s : K) (n : ℕ) (u l r : K) (h g : K → K) (a b : Fin 2) (xs : Rapidities K) :
    orderD s n (fun z => l*h z+r*g z) u a b xs=l • orderD s n h u a b xs+r • orderD s n g u a b xs := by
  induction xs generalizing u b with
  | nil => by_cases he : a=b <;> simp [orderD,he,add_mul,add_smul,smul_smul,mul_assoc]
  | cons v xs ih =>
    obtain ⟨v,c⟩ := v
    simp only [orderD,ih,map_add,map_smul]
    module

def terminalA (s : K) (n : ℕ) (u : K) (xs : Rapidities K) : (K → K) →ₗ[K] Wave K where
  toFun h := orderA s n h u xs
  map_add' h g := by change orderA s n (fun z => h z+g z) u xs=_; simpa using orderA_lin s n u 1 1 h g xs
  map_smul' r h := by change orderA s n (fun z => r*h z) u xs=_; simpa using orderA_lin s n u r 0 h h xs

def terminalD (s : K) (n : ℕ) (u : K) (a b : Fin 2) (xs : Rapidities K) : (K → K) →ₗ[K] Wave K where
  toFun h := orderD s n h u a b xs
  map_add' h g := by change orderD s n (fun z => h z+g z) u a b xs=_; simpa using orderD_lin s n u 1 1 h g a b xs
  map_smul' r h := by change orderD s n (fun z => r*h z) u a b xs=_; simpa using orderD_lin s n u r 0 h h a b xs

theorem orderA_congr (s : K) (n : ℕ) (u : K) (h g : K → K) (xs : Rapidities K)
    (hu : h u=g u) (hg : ∀ p∈xs,h p.1=g p.1) : orderA s n h u xs=orderA s n g u xs := by
  induction xs generalizing u with
  | nil => simp [orderA,hu]
  | cons v xs ih =>
    obtain ⟨v,b⟩ := v
    have rest (p) (hp : p∈xs) := hg p (List.mem_cons_of_mem _ hp)
    simp only [orderA,ih _ hu rest,ih _ (hg _ List.mem_cons_self) rest]

theorem orderD_congr (s : K) (n : ℕ) (u : K) (a b : Fin 2) (h g : K → K) (xs : Rapidities K)
    (hu : h u=g u) (hg : ∀ p∈xs,h p.1=g p.1) : orderD s n h u a b xs=orderD s n g u a b xs := by
  induction xs generalizing u b with
  | nil => simp [orderD,hu]
  | cons v xs ih =>
    obtain ⟨v,c⟩ := v
    have rest (p) (hp : p∈xs) := hg p (List.mem_cons_of_mem _ hp)
    simp only [orderD,ih _ _ hu rest,ih _ _ (hg _ List.mem_cons_self) rest]

/-- A linear measurement depending on finitely many spectral labels
is determined by its values on powers of any separating coordinate. -/
theorem terminal_interpolation {V : Type*} [AddCommGroup V] [Module K V]
    (F : (K → K) →ₗ[K] V) (S : Finset K) (r : K → K) (hi : Set.InjOn r S)
    (locality : ∀ f g : K → K,(∀ z∈S,f z=g z) → F f=F g)
    (moments : ∀ m : ℕ,F (fun z => r z^m)=0) (h : K → K) : F h=0 := by
  classical
  let P := Lagrange.interpolate S r h
  rw [locality h (fun z => P.eval (r z)) (fun z hz => (Lagrange.eval_interpolate_at_node h hi hz).symm)]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    change F ((fun z => p.eval (r z))+(fun z => q.eval (r z)))=0
    rw [map_add,hp,hq,add_zero]
  | monomial m c =>
    have eq : (fun z => (Polynomial.monomial m c).eval (r z))=c • (fun z => r z^m) := by
      funext z; simp
    rw [eq,map_smul,moments,smul_zero]

end Baxter.XYZ.Honeycomb.Bethe
