/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZPhysicalBalancedSector
import Baxter.XYZColourSectorTrace
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb

private theorem extend_eigen {S B : Type*} [Fintype S] [DecidableEq S]
    (T : Matrix S S ℂ) (f : S → B) (A : B → Prop) [DecidablePred (A ∘ f)]
    (zeros : ∀ s t,f s≠f t → T s t=0) (value : ℂ)
    (v : {s // (A ∘ f) s} → ℂ) (hv : v≠0)
    (eq : (T.submatrix Subtype.val Subtype.val) *ᵥ v=value • v) :
    ∃ p,A p ∧ ∃ u : S → ℂ,u≠0 ∧ T *ᵥ u=value • u ∧ ∀ s,u s≠0 → f s=p := by
  classical
  obtain ⟨s,hs⟩ : ∃ s,v s≠0 := by contrapose! hv; exact funext hv
  let p := f s.val
  have ap : A p := s.property
  have yes {t : S} (h : f t=p) : (A ∘ f) t := by
    change A (f t)
    rw [h]
    exact ap
  let u (t : S) := if h : f t=p then v ⟨t,yes h⟩ else 0
  refine ⟨p,ap,u,?_,?_,?_⟩
  · intro h
    exact hs (by simpa [u,p] using congrFun h s.val)
  · funext i
    change (∑ t,T i t*u t)=value*u i
    rw [←Fintype.sum_subtype_add_sum_subtype (A ∘ f)]
    have outside (t : {s // ¬(A ∘ f) s}) : u t.val=0 := by
      apply dif_neg
      intro h
      exact t.property (yes h)
    simp only [outside,mul_zero,Finset.sum_const_zero,add_zero]
    by_cases hi : f i=p
    · have h := congrFun eq (⟨i,yes hi⟩ : {s // (A ∘ f) s})
      change (∑ t : {s // (A ∘ f) s},T i t.val*v t)=value*v ⟨i,yes hi⟩ at h
      rw [show u i=v ⟨i,yes hi⟩ from dif_pos hi,←h]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : f t.val=p
      · simp [u,ht]
      · simp [zeros i t.val (fun e => ht (e ▸ hi))]
    · rw [show u i=0 from dif_neg hi,mul_zero]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : f t.val=p
      · simp [zeros i t.val (fun e => hi (e.trans ht))]
      · simp [u,ht]
  · intro t ht
    by_contra he
    exact ht (dif_neg he)

private theorem spectrum_vector {S : Type*} [Fintype S] [DecidableEq S]
    (T : Matrix S S ℂ) (value : ℂ) (h : value∈spectrum ℂ T) :
    ∃ v : S → ℂ,v≠0 ∧ T *ᵥ v=value • v := by
  have h' : value∈spectrum ℂ T.toLin' := by rwa [Matrix.spectrum_toLin']
  obtain ⟨v,hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum h').exists_hasEigenvector
  exact ⟨v,hv.2,hv.apply_eq_smul⟩

private def evenMatrix (x : ℕ) [NeZero x] : Matrix (EvenRow x) (EvenRow x) ℂ :=
  (Nat.castRingHom ℂ).mapMatrix (evenTransfer x)

/-- Each eigenvalue of the entire even-population transfer occurs on a
balanced physical row wave function. No choice of Bethe roots enters. -/
theorem even_spectrum_balanced (n : ℕ) [NeZero (3*(2*n))] (value : ℂ)
    (hy : value∈spectrum ℂ (evenMatrix (3*(2*n)))) :
    ∃ u : (Fin (3*(2*n)) → Fin 3) → ℂ,u≠0 ∧ physicalTransfer (3*(2*n)) *ᵥ u=value • u ∧
      ∀ w,u w≠0 → ∀ d,wordCount w d=2*n := by
  let x := 3*(2*n)
  let T : Matrix (BoundaryRow x) (BoundaryRow x) ℂ := (Nat.castRingHom ℂ).mapMatrix (colourTransfer x)
  let f (w : BoundaryRow x) := rowMultiplicity w
  let A (p : Fin 3 → ℕ) := ∀ d,Even (p d)
  classical
  obtain ⟨v,hv,ev⟩ := spectrum_vector _ _ hy
  have Z (s t : BoundaryRow x) (h : f s≠f t) : T s t=0 := by
    obtain ⟨d,hd⟩ := Function.ne_iff.mp h
    change (colourTransfer x s t:ℂ)=0
    rw [transfer_sector_zero s t d hd,Nat.cast_zero]
  obtain ⟨p,ep,u,hu,eu,wu⟩ := extend_eigen T f A Z value v hv ev
  obtain ⟨s,hs⟩ : ∃ s,u s≠0 := by contrapose! hu; exact funext hu
  have pop : (∑ d,p d)=x := by
    rw [←wu s hs]
    change (∑ d,∑ i : ZMod x,if s i=d then (1:ℕ) else 0)=x
    rw [Finset.sum_comm]
    simp [ZMod.card]
  let E : (Fin x → Fin 3) ≃ BoundaryRow x := Equiv.arrowCongr (ZMod.finEquiv x).toEquiv (Equiv.refl _)
  have EE (t : Fin x → Fin 3) : E t=zrow t := rfl
  refine physical_balanced_eigenvalue n value p ep pop (u ∘ E)
    (fun h => hu (funext fun t => by simpa using congrFun h (E.symm t))) ?_ ?_
  · funext t
    change (∑ s,T (E t) (E s)*u (E s))=value*u (E t)
    exact (Equiv.sum_comp E (fun s => T (E t) s*u s)).trans (congrFun eu (E t))
  · intro w hw d
    rw [←zrow_count,←EE]
    exact congrFun (wu (E w) hw) d

private theorem trace_bound {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℂ)
    (y : ℕ) (hy : 0<y) (q : ℝ) (hq : 0≤q) (h : ∀ v ∈ spectrum ℂ T,‖v‖≤q) :
    ‖(T^y).trace‖≤(Fintype.card S:ℝ)*q^y := by
  classical
  let p := (T^y).charpoly
  have bound (u : ℂ) (hu : u∈p.roots) : ‖u‖≤q^y := by
    have e := Matrix.mem_spectrum_of_isRoot_charpoly (B:=T^y) (Polynomial.isRoot_of_mem_roots hu)
    rw [spectrum.map_pow_of_pos T hy] at e
    obtain ⟨v,hv,rfl⟩ := e
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h v hv) y
  have cnt : p.roots.card≤Fintype.card S := (Polynomial.card_roots' p).trans_eq (T^y).charpoly_natDegree_eq_dim
  rw [Matrix.trace_eq_sum_roots_charpoly]
  change ‖p.roots.sum‖≤_
  calc
    _ ≤ (p.roots.map norm).sum := norm_multiset_sum_le _
    _ ≤ (p.roots.map norm).card • q^y := Multiset.sum_le_card_nsmul _ _ (by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
      exact bound u hu)
    _ ≤ _ := by simp only [Multiset.card_map,nsmul_eq_mul]; gcongr

/-- A bound on the finite balanced transfer spectrum bounds the number of
physical colourings on an arbitrary x by y torus with the explicit
six-copy seam cost. -/
theorem physical_count_balanced_bound (x y : ℕ) [NeZero x] [NeZero y] (q : ℝ) (hq : 0≤q)
    (h : ∀ (value : ℂ) (u : (Fin (3*(2*x)) → Fin 3) → ℂ),u≠0 →
      physicalTransfer (3*(2*x)) *ᵥ u=value • u →
      (∀ w,u w≠0 → ∀ d,wordCount w d=2*x) → ‖value‖≤q) :
    (Nat.card (Colouring x y):ℝ)^6≤(3^y*(x+1:ℝ)^3)^6*(3^(6*x)*q^y) := by
  classical
  let M := evenMatrix (3*(2*x))
  have b := trace_bound M y (NeZero.pos _) q hq (fun value hv => by
    obtain ⟨u,hu,eu,wu⟩ := even_spectrum_balanced x value hv
    exact h value u hu eu wu)
  have castTrace (n : ℕ) [NeZero n] : ((evenMatrix n)^y).trace=
      (((evenTransfer n)^y).trace:ℂ) := by
    change (((Nat.castRingHom ℂ).mapMatrix (evenTransfer n))^y).trace=_
    rw [←map_pow]
    change (∑ i:EvenRow n,(((evenTransfer n)^y) i i:ℂ))=↑(∑ i:EvenRow n,((evenTransfer n)^y) i i)
    simp
  change ‖((evenMatrix (3*(2*x)))^y).trace‖≤_ at b
  rw [castTrace,Complex.norm_natCast] at b
  have size : Fintype.card (EvenRow (3*(2*x)))≤3^(3*(2*x)) := by
    simpa [BoundaryRow,ZMod.card] using Fintype.card_subtype_le
      (fun v : BoundaryRow (3*(2*x)) => ∀ d,Even (rowMultiplicity v d))
  have e : 3*(2*x)=6*x := by omega
  have H' : (((evenTransfer (3*(2*x)))^y).trace:ℝ)≤3^(3*(2*x))*q^y := b.trans (by gcongr; exact_mod_cast size)
  have traceEq (n m : ℕ) [NeZero n] [NeZero m] (h : n=m) :
      ((evenTransfer n)^y).trace=((evenTransfer m)^y).trace := by subst m; rfl
  rw [traceEq _ _ e,e] at H'
  have H := H'
  calc
    _ ≤ (3^y*(x+1:ℝ)^3)^6*(((evenTransfer (6*x))^y).trace:ℝ) := by
      exact_mod_cast colour_count_even_trace x y
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

end Baxter.XYZ.Honeycomb
