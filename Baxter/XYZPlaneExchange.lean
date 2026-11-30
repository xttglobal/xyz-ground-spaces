/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZTriangularExchange

noncomputable section
open Matrix
namespace Baxter.XYZ

abbrev Plane := Cell 0 0
def planeInteger (a : ZMod 0) : ℤ := a
def planeColour (u : Plane) : ZMod 3 := Int.castRingHom (ZMod 3) (planeInteger u.1-planeInteger u.2)

/-- Local frustration-free amplitudes on a finite set of sites in the plane.
Every elementary face contained in this set imposes its physical kernel. -/
def PlaneLocal {k : ℕ} (R : Finset Plane) (z : ℝ) (v : Word (R × Fin k) → ℂ) : Prop :=
  OnsiteSymmetric v ∧ ∀ f : Face (R × Fin k),
    (∃ q : Plane × Bool, ∃ π : Equiv.Perm (Fin 3), ∀ i, (f i).1.val = triSites q (π i)) →
      liftFace f (h z-e z • 1) *ᵥ v=0

/-- A finite set forces the exchange in every larger region. -/
def PlaneForcesSwap (k : ℕ) (z : ℝ) (u w : Plane) : Prop :=
  ∃ T : Finset Plane, ∃ hu : u∈T, ∃ hw : w∈T,
    ∀ (R : Finset Plane) (hR : T⊆R) (v : Word (R × Fin k) → ℂ), PlaneLocal R z v →
      ∀ i j : Fin k, Equiv.swap ((⟨u,hR hu⟩:R),i) ((⟨w,hR hw⟩:R),j) ∈ symmetries v

private theorem at_site (k : ℕ) (z : ℝ) (u : Plane) : PlaneForcesSwap k z u u :=
  ⟨{u},by simp,by simp,fun _ _ _ h _ _ => onsite_swap h.1 _ _ _⟩

private theorem swap_trans {k : ℕ} (hk : 0<k) (z : ℝ) {u v w : Plane}
    (h₁ : PlaneForcesSwap k z u v) (h₂ : PlaneForcesSwap k z v w) : PlaneForcesSwap k z u w := by
  obtain ⟨T,hu,hv,H⟩ := h₁
  obtain ⟨U,_,hw,J⟩ := h₂
  refine ⟨T∪U,Finset.mem_union_left U hu,Finset.mem_union_right T hw,?_⟩
  intro R hR f hf i j
  exact SubmonoidClass.swap_mem_trans (symmetries f)
    (H R (Finset.Subset.trans Finset.subset_union_left hR) f hf i ⟨0,hk⟩)
    (J R (Finset.Subset.trans Finset.subset_union_right hR) f hf ⟨0,hk⟩ j)

private theorem swap_symm {k : ℕ} {z : ℝ} {u w : Plane} (h : PlaneForcesSwap k z u w) :
    PlaneForcesSwap k z w u := by
  obtain ⟨T,hu,hw,H⟩ := h
  exact ⟨T,hw,hu,fun R hR v hv i j => by rw [Equiv.swap_comm]; exact H R hR v hv j i⟩

private theorem step_forced (k : ℕ) (z : ℝ) (hz : 0<z) (hz' : z<1) (u : Plane) (b : Bool) :
    PlaneForcesSwap k z u (u+(if b then (-2,1) else (1,1))) := by
  obtain ⟨g,h0,h4,faces⟩ := geometric_seed (x:=0) (y:=0) (dvd_zero _) (dvd_zero _) u b
  let T := Finset.univ.image g
  have inT (i) : g i∈T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨T,h0 ▸ inT 0,h4 ▸ inT 4,?_⟩
  intro R hR v hv i j
  let f : Fin 6 ↪ (R × Fin k) :=
    ⟨fun t => (⟨g t,hR (inT t)⟩,if t=0 then i else j),
     fun _ _ he => g.injective (congrArg (fun q : R × Fin k => q.1.val) he)⟩
  have H (t) : liftFace ((seedFace t).trans f) (h z-e z • 1) *ᵥ v=0 :=
    hv.2 _ (faces t)
  have e0 : f 0 = ((⟨u,hR (h0 ▸ inT 0)⟩:R),i) := by apply Prod.ext <;> simp [f,h0]
  have e4 : f 4 = ((⟨_,hR (h4 ▸ inT 4)⟩:R),j) := by apply Prod.ext <;> simp [f,h4]
  intro s
  simpa only [e0,e4] using embedded_exchange z hz hz' f v H s

/-- Each equal-colour pair on the infinite lattice has a finite physical witness. -/
theorem plane_same_colour_forced {k : ℕ} (hk : 0<k) (z : ℝ) (hz : 0<z) (hz' : z<1)
    (u w : Plane) (hc : planeColour u=planeColour w) : PlaneForcesSwap k z u w := by
  let G : AddSubgroup Plane := {
    carrier := {d | ∀ t, PlaneForcesSwap k z t (t+d)}
    zero_mem' := fun t => by simpa using at_site k z t
    add_mem' := fun ha hb t => by simpa [add_assoc] using swap_trans hk z (ha t) (hb _)
    neg_mem' := fun {d} hd t => by simpa using swap_symm (hd (t + -d)) }
  have ha : ((1,1):Plane)∈G := fun t => step_forced k z hz hz' t false
  have hb : ((-2,1):Plane)∈G := fun t => step_forced k z hz hz' t true
  let p : ℤ := w.1-u.1
  let q : ℤ := w.2-u.2
  have hd : (3:ℤ)∣q-p := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold planeColour at hc
    change Int.castRingHom (ZMod 3) ((planeInteger w.2-planeInteger u.2)-
      (planeInteger w.1-planeInteger u.1))=0
    simp only [map_sub] at hc ⊢
    linear_combination hc
  obtain ⟨m,hm⟩ := hd
  have hG := G.add_mem (G.zsmul_mem ha (q-m)) (G.zsmul_mem hb m)
  have he : (q-m) • ((1,1):Plane) + m • ((-2,1):Plane) = w-u := by
    apply Prod.ext
    · change (q-m)*1 + m*(-2)=p
      omega
    · change (q-m)*1 + m*1=q
      ring
  rw [he] at hG
  simpa using (show ∀ t, PlaneForcesSwap k z t (t+(w-u)) from hG) u

end Baxter.XYZ
