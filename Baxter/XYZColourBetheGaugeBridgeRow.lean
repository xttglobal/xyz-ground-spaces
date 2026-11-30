/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheVertex
import Baxter.XYZColourBetheNonzeroSweep

/-! Finite change of gradation on an open row.  The site colour contributes
its gauge at both ends of a vertex.  Successive rows can therefore use
different horizontal rapidities while retaining the same site gauges. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
namespace GaugeBridge
variable {K : Type*} [Field K] {d : ℕ}

def row {C : Type*} (L R : ℕ → C → C → K) (k : ℕ) (a : C) :
    List C → (C → List C → K) → K
  | [], F => F a []
  | c::cs, F =>
    L k a c * row L R (k+1) a cs (fun b ds => F b (c::ds)) +
    R k a c * row L R (k+1) c cs (fun b ds => F b (a::ds))

def siteGauge (z : ℕ → K) (k : ℕ) : List (Fin (d+2)) → K
  | [] => 1
  | c::cs => z k ^ (2*c.val) * siteGauge z (k+1) cs

def zeroFactor (r : K) (c : Fin (d+2)) := if c=0 then r else 1

theorem normSweep_mul (r : K) (X : ℕ → K) (k : ℕ) (a : Fin (d+2))
    (cs) (F : Fin (d+2) → List (Fin (d+2)) → K) (q : K) :
    normSweep r X k a cs (fun b ds => q*F b ds) = q*normSweep r X k a cs F := by
  induction cs generalizing k a F with
  | nil => rfl
  | cons c cs ih => simp only [normSweep,ih]; ring

/-- Each path preserves length and the number of zero colours on the site
and auxiliary lines together. -/
theorem normSweep_congr (r : K) (X : ℕ → K) (k : ℕ) (a : Fin (d+2))
    (cs) (F G : Fin (d+2) → List (Fin (d+2)) → K)
    (h : ∀ b ds, ds.length=cs.length →
      (b::ds).count 0=(a::cs).count 0 → F b ds=G b ds) :
    normSweep r X k a cs F=normSweep r X k a cs G := by
  induction cs generalizing k a F G with
  | nil => exact h a [] rfl rfl
  | cons c cs ih =>
    simp only [normSweep]
    congr 1
    · congr 1
      apply ih
      intro b ds len counts
      apply h b (c::ds) (by simp [len])
      simp only [List.count_cons] at counts ⊢
      omega
    · congr 1
      apply ih
      intro b ds len counts
      apply h b (a::ds) (by simp [len])
      simp only [List.count_cons] at counts ⊢
      omega

theorem normSweep_sites (r : K) (X Y : ℕ → K) (k : ℕ) (a : Fin (d+2))
    (cs : List (Fin (d+2))) (F : Fin (d+2) → List (Fin (d+2)) → K)
    (h : ∀ (i : ℕ), (k ≤ i) → (i < k + cs.length) → X i = Y i) :
    normSweep r X k a cs F=normSweep r Y k a cs F := by
  induction cs generalizing k a F with
  | nil => rfl
  | cons c cs ih =>
    have here := h k le_rfl (by simp)
    have tailSites (i : ℕ) (lo : k+1 ≤ i) (hi : i<k+1+cs.length) :
        X i=Y i := h i (by omega) (by simp only [List.length_cons]; omega)
    simp only [normSweep,here,ih (k+1) _ _ tailSites]

theorem normSweep_zero (r : K) (X : ℕ → K) (k : ℕ) (a : Fin (d+2)) (cs) :
    normSweep r X k a cs (fun _ _ => 0)=0 := by
  induction cs generalizing k a with
  | nil => rfl
  | cons c cs ih => simp [normSweep,ih]

/-- The first row sees `z` zero sites, and each extracted nonzero auxiliary
colour increases the number of zero sites by one for the following row. -/
def zeroExponent (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => z+zeroExponent (z+1) l

theorem zeroExponent_eq_sum (z n : ℕ) :
    zeroExponent z n=∑ i ∈ Finset.range n,(z+i) := by
  induction n generalizing z with
  | zero => simp [zeroExponent]
  | succ n ih =>
    rw [zeroExponent,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero]
    simp_rw [show ∀ i : ℕ,z+1+i=z+(i+1) from fun i => by omega]
    omega

def squares (vs : List K) := (vs.map (fun v => v^2)).prod

theorem squares_ne_zero (vs : List K) (h : ∀ v∈vs,v≠0) : squares vs≠0 := by
  induction vs with
  | nil => simp [squares]
  | cons v vs ih =>
    exact mul_ne_zero (pow_ne_zero _ (h v List.mem_cons_self))
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem row_gauge (r u : K) (X z : ℕ → K)
    (L R : ℕ → Fin (d+2) → Fin (d+2) → K)
    (left : ∀ k (a c : Fin (d+2)), u^(2*a.val)*z k^(2*c.val)*L k a c =
      zeroFactor r c*normStraight r (X k) a c*(u^(2*a.val)*z k^(2*c.val)))
    (right : ∀ k (a c : Fin (d+2)), u^(2*a.val)*z k^(2*c.val)*R k a c =
      zeroFactor r c*normExchange r (X k) a c*(u^(2*c.val)*z k^(2*a.val)))
    (k : ℕ) (a : Fin (d+2)) (cs) (F : Fin (d+2) → List (Fin (d+2)) → K) :
    u^(2*a.val)*siteGauge z k cs*row L R k a cs F =
      r^(cs.count 0)*normSweep r X k a cs
        (fun b ds => u^(2*b.val)*siteGauge z k ds*F b ds) := by
  induction cs generalizing a k F with
  | nil => simp [row,normSweep,siteGauge]
  | cons c cs ih =>
    have cnt : r^((c::cs).count 0)=zeroFactor r c*r^(cs.count 0) := by
      by_cases hc : c=0 <;> simp [hc,zeroFactor,pow_succ,mul_comm]
    let T (p j : Fin (d+2)) := normSweep r X (k+1) p cs
      (fun b ds => u^(2*b.val)*siteGauge z (k+1) ds*F b (j::ds))
    have tailEq (p j : Fin (d+2)) := ih (k:=k+1) (a:=p) (fun b ds => F b (j::ds))
    have out (p j : Fin (d+2)) : normSweep r X (k+1) p cs
        (fun b ds => u^(2*b.val)*siteGauge z k (j::ds)*F b (j::ds)) =
        z k^(2*j.val)*T p j := by
      rw [←normSweep_mul]
      congr 1
      funext b ds
      simp only [siteGauge]; ring
    simp only [row,siteGauge,normSweep,cnt]
    simp only [siteGauge] at out
    rw [out,out]
    calc
      _ = (u^(2*a.val)*z k^(2*c.val)*L k a c)*
            (siteGauge z (k+1) cs*row L R (k+1) a cs (fun b ds => F b (c::ds))) +
          (u^(2*a.val)*z k^(2*c.val)*R k a c)*
            (siteGauge z (k+1) cs*row L R (k+1) c cs (fun b ds => F b (a::ds))) := by ring
      _ = zeroFactor r c*normStraight r (X k) a c*z k^(2*c.val)*
            (u^(2*a.val)*siteGauge z (k+1) cs*row L R (k+1) a cs (fun b ds => F b (c::ds))) +
          zeroFactor r c*normExchange r (X k) a c*z k^(2*a.val)*
            (u^(2*c.val)*siteGauge z (k+1) cs*row L R (k+1) c cs (fun b ds => F b (a::ds))) := by
              rw [left,right]; ring
      _ = _ := by rw [tailEq,tailEq]; dsimp [T]; ring

private theorem local_straight (s t X : K) (e : Fin (d+2) → Fin 3)
    (inj : Function.Injective e) (h : t^6=s^3*X) (a c : Fin (d+2)) :
    straight s t (e a) (e c)=zeroFactor (s^3) c*normStraight (s^3) X a c := by
  simp only [straight,inj.eq_iff,h,zeroFactor,normStraight]
  split_ifs <;> ring

private theorem local_exchange (s t X : K) (ht : t≠0) (h : t^6=s^3*X)
    (e : Fin (d+2) → Fin 3) (offset : ℕ) (ev : ∀ a,(e a).val=a.val+offset)
    (a c : Fin (d+2)) :
    t^(2*a.val)*exchange s t (e a) (e c) =
    zeroFactor (s^3) c*normExchange (s^3) X a c*t^(2*c.val) := by
  by_cases eq : a=c
  · simp [eq,exchange,normExchange]
  have ne : e a≠e c := fun h' => eq (Fin.ext (by
    have h'' := congrArg Fin.val h'; simpa only [ev,Nat.add_right_cancel_iff] using h''))
  have lt : e a<e c ↔ a<c := by change (e a).val < (e c).val ↔ a.val<c.val; simp [ev]
  have G := vertex_gauge s t (e a) (e c) (e c) (e a)
  simp [vertex,homogeneousVertex,ne,Ne.symm ne,lt,ev,Nat.mul_add,pow_add] at G
  apply mul_right_cancel₀ (pow_ne_zero (2*offset) ht)
  calc
    _ = t^(2*a.val)*t^(2*offset)*exchange s t (e a) (e c) := by ring
    _ = _ := by
      rw [G,h]
      unfold zeroFactor normExchange
      by_cases ac : a<c
      · have nz : c≠0 := by intro e'; subst c; exact (Fin.not_lt_zero _ ac)
        simp [eq,ac,nz]; ring
      · split_ifs <;> simp_all <;> ring

theorem local_gauges (s u v X : K) (hu : u≠0) (hv : v≠0)
    (h : (u/v)^6=s^3*X) (e : Fin (d+2) → Fin 3) (offset : ℕ)
    (inj : Function.Injective e) (ev : ∀ a,(e a).val=a.val+offset)
    (a c : Fin (d+2)) :
    u^(2*a.val)*v^(2*c.val)*straight s (u/v) (e a) (e c) =
      zeroFactor (s^3) c*normStraight (s^3) X a c*(u^(2*a.val)*v^(2*c.val)) ∧
    u^(2*a.val)*v^(2*c.val)*exchange s (u/v) (e a) (e c) =
      zeroFactor (s^3) c*normExchange (s^3) X a c*(u^(2*c.val)*v^(2*a.val)) := by
  constructor
  · rw [local_straight s (u/v) X e inj h]; ring
  · have G := local_exchange s (u/v) X (div_ne_zero hu hv) h e offset ev a c
    rw [div_pow,div_pow] at G
    field_simp [hv] at G
    linear_combination G

end GaugeBridge
end Baxter.XYZ.Honeycomb.Bethe
