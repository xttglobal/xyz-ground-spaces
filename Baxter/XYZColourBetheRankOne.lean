/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheExchange

/-! Normal ordering for commuting creation operators, as used on the second
Bethe level. The unwanted terms are indexed by omission of one root. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def omitSum {R T : Type*} [AddCommMonoid T] : List R → (R → List R → T) → T
  | [],_ => 0
  | v::xs,F => F v xs+omitSum xs (fun w ys => F w (v::ys))

private theorem omit_linear {R M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (L : M →+ N) (xs : List R) (F : R → List R → M) :
    L (omitSum xs F)=omitSum xs (fun w ys => L (F w ys)) := by
  induction xs generalizing F with
  | nil => exact L.map_zero
  | cons v xs ih => simp only [omitSum,map_add,ih]

private theorem omit_sub {R : Type*} (xs : List R) (F G : R → List R → V) :
    omitSum xs (fun w ys => F w ys-G w ys)=omitSum xs F-omitSum xs G := by
  induction xs generalizing F G with
  | nil => simp [omitSum]
  | cons v xs ih => simp only [omitSum,ih]; abel

private theorem omit_congr {R : Type*} (xs : List R) (F G : R → List R → V)
    (h : ∀ w∈xs,∀ ys,F w ys=G w ys) : omitSum xs F=omitSum xs G := by
  induction xs generalizing F G with
  | nil => rfl
  | cons v xs ih => exact congrArg₂ (·+·) (h v List.mem_cons_self _) (ih _ _ (fun w hw ys => h w (List.mem_cons_of_mem _ hw) _))

def creationProduct (B : K → Module.End K V) (v₀ : V) : List K → V
  | [] => v₀
  | q::qs => B q (creationProduct B v₀ qs)

def scatteringProduct (F : K → K → K) (u : K) (qs : List K) := (qs.map (F u)).prod

def unwanted (F G : K → K → K) (A : K → K) (B : K → Module.End K V) (v₀ : V)
    (u : K) (xs : List K) := omitSum xs (fun w ys =>
    (G u w*A w*scatteringProduct F w ys) • B u (creationProduct B v₀ ys))

private theorem unwanted_cons (F G : K → K → K) (A : K → K) (B : K → Module.End K V) (v₀ : V)
    (u v : K) (xs : List K) (comm : B v*B u=B u*B v)
    (scalar : ∀ w∈xs,F u v*G u w-G u v*G v w=G u w*F w v) :
    unwanted F G A B v₀ u (v::xs)=
      (G u v*A v*scatteringProduct F v xs) • B u (creationProduct B v₀ xs)+
      ((F u v) • B v (unwanted F G A B v₀ u xs)-(G u v) • B u (unwanted F G A B v₀ v xs)) := by
  change _+_= _+_
  congr 1
  let P := (F u v) • B v
  let Q := (G u v) • B u
  change _=P.toAddMonoidHom (omitSum xs _)-Q.toAddMonoidHom (omitSum xs _)
  rw [omit_linear P.toAddMonoidHom,omit_linear Q.toAddMonoidHom,←omit_sub]
  apply omit_congr
  intro w hw ys
  let z := creationProduct B v₀ ys
  have E := congrArg (fun T : Module.End K V => T z) comm
  change B v (B u z)=B u (B v z) at E
  change (G u w*A w*(F w v*scatteringProduct F w ys)) • B u (B v z)=
    F u v • B v ((G u w*A w*scatteringProduct F w ys) • B u z)-
    G u v • B u ((G v w*A w*scatteringProduct F w ys) • B v z)
  rw [map_smul,map_smul,E,smul_smul,smul_smul,←sub_smul]
  congr 1
  linear_combination -(A w*scatteringProduct F w ys)*(scalar w hw)

theorem rankOne_action (F G : K → K → K) (a₀ : K → K) (A B : K → Module.End K V) (v₀ : V)
    (S : Set K) (vac : ∀ u∈S,A u v₀=a₀ u • v₀)
    (exchangeAB : ∀ u∈S,∀ v∈S,u≠v → A u*B v=F u v • (B v*A u)-G u v • (B u*A v))
    (exchangeBB : ∀ u∈S,∀ v∈S,u≠v → B v*B u=B u*B v)
    (scalar : ∀ u∈S,∀ v∈S,∀ w∈S,u≠v → u≠w → v≠w →
      F u v*G u w-G u v*G v w=G u w*F w v)
    (u : K) (hu : u∈S) (xs : List K) (hs : ∀ z∈xs,z∈S) (uniq : (u::xs).Nodup) :
    A u (creationProduct B v₀ xs)=
      (a₀ u*scatteringProduct F u xs) • creationProduct B v₀ xs-unwanted F G a₀ B v₀ u xs := by
  induction xs generalizing u with
  | nil => simpa [creationProduct,scatteringProduct,unwanted,omitSum] using vac u hu
  | cons v xs ih =>
    have hv := hs v List.mem_cons_self
    have ht (z) (h : z∈xs) := hs z (List.mem_cons_of_mem _ h)
    have nu := List.nodup_cons.mp uniq
    have uv : u≠v := fun h => nu.1 (h ▸ List.mem_cons_self)
    have ux (z) (hz : z∈xs) : u≠z := fun h => nu.1 (h ▸ List.mem_cons_of_mem _ hz)
    have vx (z) (hz : z∈xs) : v≠z := fun h => (List.nodup_cons.mp nu.2).1 (h ▸ hz)
    have H := congrArg (fun T : Module.End K V => T (creationProduct B v₀ xs)) (exchangeAB u hu v hv uv)
    change A u (B v (creationProduct B v₀ xs))=F u v • B v (A u (creationProduct B v₀ xs))-
      G u v • B u (A v (creationProduct B v₀ xs)) at H
    have un := unwanted_cons F G a₀ B v₀ u v xs (exchangeBB u hu v hv uv)
      (fun w hw => scalar u hu v hv w (ht w hw) uv (ux w hw) (vx w hw))
    rw [creationProduct,H,ih u hu ht (List.nodup_cons.mpr ⟨fun h => nu.1 (List.mem_cons_of_mem _ h),nu.2.tail⟩),ih v hv ht nu.2,un]
    simp only [scatteringProduct,List.map_cons,List.prod_cons,map_sub,map_smul]
    module

end Baxter.XYZ.Honeycomb.Bethe
