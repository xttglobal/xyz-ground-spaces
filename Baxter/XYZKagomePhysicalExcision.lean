/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeSquareLocalizations
import Baxter.XYZKagomeAffineRows

/-! The augmented square on an arbitrary affine chart of the ambient
spin product is exact for the physical Koszul differential. -/
noncomputable section
namespace Baxter.XYZ
open Cech

variable {x y : ℕ} [NeZero x] [NeZero y]

private theorem generated_eq_span {R : Type*} [CommRing R] (rows : List R) :
    LocalKoszul.generated rows=Ideal.span {r | r∈rows} := by
  induction rows with
  | nil => simp [LocalKoszul.generated]
  | cons t l ih =>
    rw [LocalKoszul.generated,ih]
    have e : {r | r∈t::l}=({t} : Set R) ∪ {r | r∈l} := by ext r; simp
    rw [e,Ideal.span_union,sup_comm]

def mixedChartRows (z : ℂ) (s : Word (Edge x y)) : List (ChartRing x y) :=
  (Finset.univ.toList : List ((Cell x y × Bool) × Bool)).map (fun a => chartFaceRow z s a.1 a.2)

private theorem mixedChart_generated (z : ℂ) (s : Word (Edge x y)) :
    LocalKoszul.generated (mixedChartRows z s)=chartFaceIdeal z s := by
  rw [generated_eq_span,chartFaceIdeal]
  congr 1
  ext r
  simp [mixedChartRows,Set.mem_range]

theorem physical_mixed_excision (z : ℂ) (hz : z^2≠1) (s : Word (Edge x y)) :
    let C := LocalKoszul.complex (ChartRing x y) (mixedChartRows z s)
    let S := Submonoid.powers (chartProduct s false)
    let T := Submonoid.powers (chartProduct s true)
    let i := toLeft S C.V
    let j := toLeft T C.V
    let p := fromLeft S T C.V
    let q := fromRight S T C.V
    ∀ (X : C.V) (Y : LocalizedModule S C.V) (Z : LocalizedModule T C.V) (W : LocalizedModule (S ⊔ T) C.V),
    C.D X=0 → localizedEnd S C.D Y=i X → localizedEnd T C.D Z=j X →
    localizedEnd (S ⊔ T) C.D W=p Y-q Z →
    ∃ A B E F, C.D A=X ∧ i A-localizedEnd S C.D B=Y ∧ j A-localizedEnd T C.D E=Z ∧
      q E-p B+localizedEnd (S ⊔ T) C.D F=W := by
  dsimp only
  intro X Y Z W
  apply localized_koszul_excision (mixedChartRows z s) (chartProduct s false) (chartProduct s true) _ X Y Z W
  intro n m
  rw [mixedChart_generated]
  let powers (b : Bool) := if b then m else n
  have h := physical_chart_unit z hz s powers
  have he : Set.range (fun b => (chartProduct s b)^powers b) =
      {chartProduct s false^n,chartProduct s true^m} := by
    ext r
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨b,rfl⟩
      cases b <;> simp [powers]
    · rintro (rfl | rfl)
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  rwa [he] at h

end Baxter.XYZ
