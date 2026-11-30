/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPerron
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Matrix Set Filter
open scoped Topology
namespace Baxter.XYZ.Honeycomb.Perron

variable {S : Type*} [Fintype S] {B : Type*} [TopologicalSpace B]

abbrev UnitWave (S : Type*) [Fintype S] := Metric.sphere (0 : S → ℝ) 1

private theorem wave_nonzero (v : UnitWave S) : v.val≠0 := by
  have h := mem_sphere_zero_iff_norm.mp v.property
  intro e
  simp [e] at h

private def flip (v : UnitWave S) : UnitWave S :=
  ⟨-v.val,mem_sphere_zero_iff_norm.mpr (norm_neg v.val ▸ mem_sphere_zero_iff_norm.mp v.property)⟩

def Mixed (C : S → Prop) (v : UnitWave S) :=
  (∃ i : {i // C i},v.val i≤0) ∧ (∃ j : {j // C j},0≤v.val j)

private theorem continuous_coord (i : S) : Continuous (fun v : UnitWave S => v.val i) :=
  (continuous_apply i).comp continuous_subtype_val

private theorem mixed_closed (C : S → Prop) : IsClosed {v : UnitWave S | Mixed C v} := by
  classical
  simp only [Mixed,setOf_and,setOf_exists]
  exact (isClosed_iUnion_of_finite fun (i : {i // C i}) => isClosed_le (continuous_coord i.val) continuous_const).inter
    (isClosed_iUnion_of_finite fun (i : {i // C i}) => isClosed_le continuous_const (continuous_coord i.val))

def HasWave (A : B → Matrix S S ℝ) (q : B → ℝ) (K : Set (UnitWave S)) (s : B) :=
  ∃ v : UnitWave S,A s *ᵥ v.val=q s • v.val ∧ v∈K

private theorem wave_closed (A : B → Matrix S S ℝ) (q : B → ℝ)
    (ha : ∀ i j,Continuous (fun s => A s i j)) (hq : Continuous q)
    {K : Set (UnitWave S)} (hk : IsClosed K) : IsClosed {s | HasWave A q K s} := by
  let E : Set (B×UnitWave S) := {p | A p.1 *ᵥ p.2.val=q p.1 • p.2.val}
  have he : IsClosed E := by
    apply isClosed_eq
    · apply continuous_pi
      intro i
      change Continuous (fun p : B×UnitWave S => ∑ j,A p.1 i j*p.2.val j)
      exact continuous_finsetSum _ fun j _ => ((ha i j).comp continuous_fst).mul ((continuous_coord j).comp continuous_snd)
    · exact (hq.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)
  have h := isClosedMap_fst_of_compactSpace (E ∩ Prod.snd ⁻¹' K) (he.inter (hk.preimage continuous_snd))
  convert h using 1
  ext t
  constructor
  · rintro ⟨v,hv,hk'⟩
    exact ⟨(t,v),⟨hv,hk'⟩,rfl⟩
  · rintro ⟨⟨t,v⟩,⟨hv,hk'⟩,rfl⟩
    exact ⟨v,hv,hk'⟩

private theorem orient (A : Matrix S S ℝ) (q : ℝ) (C : S → Prop) (v : UnitWave S)
    (e : A *ᵥ v.val=q • v.val) (h : ¬Mixed C v) :
    ∃ u : UnitWave S,A *ᵥ u.val=q • u.val ∧ ∀ i,C i → 0≤u.val i := by
  classical
  by_cases n : ∃ i : {i // C i},v.val i≤0
  · refine ⟨flip v,?_,fun i hi => ?_⟩
    · change A *ᵥ (-v.val)=q • (-v.val)
      rw [Matrix.mulVec_neg,e,smul_neg]
    · change 0≤ -v.val i
      exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge fun hv => h ⟨n,⟨⟨i,hi⟩,hv⟩⟩))
  · exact ⟨v,e,fun i hi => (lt_of_not_ge fun hh => n ⟨⟨i,hi⟩,hh⟩).le⟩

/-- A continuous real eigenvalue which admits a nonnegative eigenvector at
one point has a positive eigenvector everywhere on a connected parameter set,
provided each physical transfer has a positive power. -/
theorem positive_branch [DecidableEq S] [Nonempty S] [PreconnectedSpace B]
    (A : B → Matrix S S ℝ) (q : B → ℝ)
    (ha : ∀ i j,Continuous (fun s => A s i j)) (hq : Continuous q) (qp : ∀ s,0<q s)
    (prim : ∀ s,∃ p,∀ i j,0<(A s^p) i j)
    (eigen : ∀ s,∃ v : UnitWave S,A s *ᵥ v.val=q s • v.val)
    (base : ∃ s,HasWave A q {v | ∀ i,0≤v.val i} s) :
    ∀ s,HasWave A q {v | ∀ i,0<v.val i} s := by
  classical
  let G := {s | HasWave A q {v | ∀ i,0≤v.val i} s}
  let D := {s | HasWave A q {v | Mixed (fun _ => True) v} s}
  have gc : IsClosed G := wave_closed A q ha hq (by
    simp only [setOf_forall]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_coord i))
  have dc : IsClosed D := wave_closed A q ha hq (mixed_closed _)
  have disj (s : B) (gs : s∈G) : s∉D := by
    obtain ⟨v,hv,hn⟩ := gs
    obtain ⟨p,hp⟩ := prim s
    have vp := positive (A s) hp (qp s) hv hn (wave_nonzero v)
    rintro ⟨u,eu,⟨⟨i,hi⟩,⟨j,hj⟩⟩⟩
    obtain ⟨c,ec⟩ := eigenline (A s) hp (qp s) hv vp eu
    rw [ec] at hi hj
    change c * v.val i≤0 at hi
    change 0≤c * v.val j at hj
    have cc : c=0 := le_antisymm (nonpos_of_mul_nonpos_left hi (vp i)) (nonneg_of_mul_nonneg_left hj (vp j))
    exact wave_nonzero u (by rw [ec,cc,zero_smul])
  have comp : Gᶜ=D := by
    ext s
    refine ⟨fun h => ?_,fun h g => disj s g h⟩
    by_contra hd
    obtain ⟨v,ev⟩ := eigen s
    obtain ⟨u,eu,su⟩ := orient (A s) (q s) (fun _ => True) v ev (fun hx => hd ⟨v,ev,hx⟩)
    exact h ⟨u,eu,fun i => su i trivial⟩
  have all : G=univ := IsClopen.eq_univ ⟨gc,isClosed_compl_iff.mp (comp ▸ dc)⟩ base
  intro s
  obtain ⟨v,ev,hn⟩ := (show s∈G by rw [all]; exact mem_univ _)
  obtain ⟨p,hp⟩ := prim s
  exact ⟨v,ev,positive (A s) hp (qp s) ev hn (wave_nonzero v)⟩

/-- If the endpoint eigenline is one-signed on the crystalline rows and
every other row sum is below the candidate eigenvalue, nearby nonnegative
transfers already carry a nonnegative eigenvector at that eigenvalue. -/
theorem crystal_neighbourhood (A : B → Matrix S S ℝ) (q : B → ℝ)
    (ha : ∀ i j,Continuous (fun s => A s i j)) (hq : Continuous q) (t : B) (C : S → Prop)
    (signs : ∀ v : UnitWave S,A t *ᵥ v.val=q t • v.val → ¬Mixed C v)
    (small : ∀ i,¬C i → (∑ j,A t i j)<q t) :
    ∀ᶠ s in 𝓝 t,(∀ i j,0≤A s i j) → (∃ v : UnitWave S,A s *ᵥ v.val=q s • v.val) →
      HasWave A q {v | ∀ i,0≤v.val i} s := by
  classical
  have d := wave_closed A q ha hq (mixed_closed C)
  have nt : t∉{s | HasWave A q {v | Mixed C v} s} := by
    rintro ⟨v,hv,hm⟩
    exact signs v hv hm
  have h := d.isOpen_compl.mem_nhds nt
  have rows : ∀ᶠ s in 𝓝 t,∀ i,¬C i → (∑ j,A s i j)<q s := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hc : C i
    · exact Filter.Eventually.of_forall fun _ hn => (hn hc).elim
    · have lt : ∀ᶠ s in 𝓝 t,(∑ j,A s i j)<q s :=
        (isOpen_lt (continuous_finsetSum _ fun j _ => ha i j) hq).mem_nhds (small i hc)
      exact lt.mono fun _ hh _ => hh
  filter_upwards [h,rows] with s hm hs
  intro an ⟨v,hv⟩
  obtain ⟨u,eu,hu⟩ := orient (A s) (q s) C v hv (fun hx => hm ⟨v,hv,hx⟩)
  exact ⟨u,eu,from_crystal (A s) an hs eu hu⟩

end Baxter.XYZ.Honeycomb.Perron

