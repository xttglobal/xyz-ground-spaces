/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBethePeriodic
import Baxter.XYZColourBetheOneRoot
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! Finite matrix eigenvalues and eigenvectors from polynomial
Bethe monodromy, including nonvanishing of the one-root state. -/
noncomputable section
open Matrix
namespace Baxter.XYZ.Honeycomb.Bethe

private theorem read_nonzero {K : Type*} [Field K] (x : ℕ) [NeZero x] (f : Wave K)
    (hf : f≠0) (fixed : f=lengthPart x f) : readWave (x:=x) f≠0 := by
  intro he
  apply hf
  funext cs
  by_cases hc : cs.length=x
  · let v (i : ZMod x) := cs.get ((finCongr hc).symm ((ZMod.finEquiv x).symm i))
    have H := congrFun he v
    change f (List.ofFn (v ∘ ZMod.finEquiv x))=0 at H
    have e : List.ofFn (v ∘ ZMod.finEquiv x)=cs := by
      apply List.ext_getElem
      · simpa using hc.symm
      · intro i h₁ h₂
        simp [v]
    rwa [e] at H
  · have H := congrFun fixed cs
    simpa [lengthPart,hc] using H

theorem finite_spectrum_of_wave (x : ℕ) [NeZero x] (s t L : ℂ) (f : Wave ℂ)
    (hn : f≠0) (fixed : f=lengthPart x f) (eigen : transferOp s t f=L • f) :
    L∈spectrum ℂ (periodic x (vertex s t)) := by
  let T := periodic x (vertex s t)
  have HH : T *ᵥreadWave f=L • readWave f := (readWave_transfer x s t f).trans (congrArg readWave eigen)
  rw [←Matrix.spectrum_toLin']
  apply Module.End.HasEigenvalue.mem_spectrum
  exact Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr HH,read_nonzero x f hn fixed⟩)

theorem oneRoot_spectrum {s u v : ℂ} (n : ℕ) (j : Fin 2) (hu : u≠0) (hv : v≠0)
    (hz : distinctWeight s (u/v)≠0) (hw : distinctWeight s (v/u)≠0)
    (hex : exchange s v 0 j.succ≠0) (hb : distinctWeight s v≠0)
    (root : equalWeight s v^(n+1)=distinctWeight s v^(n+1)) :
    oneValue s u v (n+1) ∈ spectrum ℂ (periodic (n+1) (vertex s u)) := by
  apply finite_spectrum_of_wave (n+1) s u _ (create s v j (seed (n+1))) (seed_B_nonzero s v n j hex hb)
  · rw [show create s v j (seed (n+1))=lengthPart (n+1) (create s v j vacuum) from entry_lengthPart ..]
    funext w
    by_cases h : w.length=n+1 <;> simp [lengthPart,h]
  · exact oneRoot_eigen j hu hv hz hw root

end Baxter.XYZ.Honeycomb.Bethe
