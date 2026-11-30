/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPaddingExtraction

noncomputable section
namespace Baxter.XYZ.Honeycomb

theorem slab_bank_count (k m : ℕ) [NeZero (3*k)] (hk : 0<k) (hm : 0<m)
    (s : ZMod (m*(3*k)) → Fin 3) :
    Nat.card (CrystalFibre (k:=k) s)^m≤Nat.card (TriangleBank (m*(3*k)))^2 := by
  classical
  let L := m*(3*k)
  have Lpos : 0<L := Nat.mul_pos hm (by omega)
  letI : NeZero L := ⟨Lpos.ne'⟩
  let A := Fin m → CrystalFibre (k:=k) s
  let pieces (f : A) (n : ℕ) := f ⟨n%m,Nat.mod_lt _ hm⟩
  let H (f : A) := slabHeight (pieces f)
  let z := seamHeight s L
  have data (f : A) (b : Bool) : ∃ P : TriangleBank L,P.2.val=triangleRead L (H f) z b := by
    apply square_triangle_bank L (dvd_mul_of_dvd_right (dvd_mul_right 3 k) m) _ _
      (fun i j => (slab_proper hk (pieces f) i j).1)
    · intro i
      have h0 := slab_row (pieces f) i 0 (by simp)
      have t0 : ∀ c : Fin 4,heightTranslate 0 c=c := by decide
      simpa only [seamHeight,t0] using h0
    · intro i
      exact slab_row (pieces f) i L (by exact ZMod.natCast_self L)
  let pack (f : A) := ((data f false).choose,(data f true).choose)
  have inj : Function.Injective pack := by
    intro f g e
    apply slab_detect hk hm f g
    exact triangle_reads_detect (H f) (H g) z (fun b => by
      rw [←(data f b).choose_spec,←(data g b).choose_spec]
      apply congrArg (fun U : TriangleBank L => U.2.val)
      cases b
      · exact congrArg Prod.fst e
      · exact congrArg Prod.snd e)
  have c := Nat.card_le_card_of_injective pack inj
  simpa only [A,Nat.card_fun,Nat.card_fin,Nat.card_prod,pow_two] using c

theorem triangle_bank_cap (L : ℕ) : ∃ a : TriAxes L,Nat.card (TriangleBank L)≤4^(3*(L+1))*Nat.card (TrianglePatch L a) := by
  classical
  let count (a : TriAxes L) := Nat.card (TrianglePatch L a)
  obtain ⟨a,_,best⟩ := Finset.exists_max_image Finset.univ count Finset.univ_nonempty
  let F := count a
  have bank : Nat.card (TriangleBank L)≤4^(3*(L+1))*F := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _b : TriAxes L,F := Finset.sum_le_sum (fun b hb => best b hb)
      _ = Nat.card (TriAxes L)*F := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        have bo : Nat.card Bool=2 := by simp [Nat.card_eq_fintype_card]
        simp only [TriAxes,Nat.card_fun,Nat.card_fin,bo,←pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        omega
  exact ⟨a,bank⟩

end Baxter.XYZ.Honeycomb

