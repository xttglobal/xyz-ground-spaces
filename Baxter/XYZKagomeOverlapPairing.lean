/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechAxis

/-! The two-affine-open augmentation pairing argument. -/
noncomputable section
namespace Baxter.XYZ.Cech

structure ChartMap (A B : DifferentialBlock) where
  map : A.space →ₗ[ℂ] B.space
  chain (x) : B.D (map x) = map (A.D x)
  signed (x) : B.sign (map x) = map (A.sign x)

structure TwoOpen where
  left : DifferentialBlock
  right : DifferentialBlock
  overlap : DifferentialBlock
  restrictL : ChartMap left overlap
  restrictR : ChartMap right overlap

abbrev TwoOpen.carrier (U : TwoOpen) := U.left.space × U.right.space × U.overlap.space

def TwoOpen.totalD (U : TwoOpen) : U.carrier →ₗ[ℂ] U.carrier where
  toFun x := (U.left.D x.1,U.right.D x.2.1,
    U.restrictR.map x.2.1-U.restrictL.map x.1-U.overlap.D x.2.2)
  map_add' _ _ := by simp [sub_eq_add_neg,add_left_comm,add_comm,add_assoc]
  map_smul' _ _ := by simp [smul_sub]

def TwoOpen.totalSign (U : TwoOpen) : U.carrier →ₗ[ℂ] U.carrier where
  toFun x := (U.left.sign x.1,U.right.sign x.2.1,-U.overlap.sign x.2.2)
  map_add' _ _ := by simp [add_comm]
  map_smul' _ _ := by simp

def TwoOpen.total (U : TwoOpen) : DifferentialBlock where
  space := ModuleCat.of ℂ U.carrier
  D := U.totalD
  sign := U.totalSign
  square v := by simp [totalD,U.left.square,U.right.square,U.overlap.square,U.restrictL.chain,U.restrictR.chain]
  invol v := by simp [totalSign,U.left.invol,U.right.invol,U.overlap.invol]
  anti v := by simp [totalD,totalSign,U.left.anti,U.right.anti,U.overlap.anti,U.restrictL.signed,U.restrictR.signed]

def TwoOpen.locallyExact (U : TwoOpen) (x : U.carrier) :=
  x.1 ∈ LinearMap.range U.left.D ∧ x.2.1 ∈ LinearMap.range U.right.D

structure ChainProduct (C E F : DifferentialBlock) where
  mul : C.space →ₗ[ℂ] E.space →ₗ[ℂ] F.space
  deriv (x y) : F.D (mul x y)=mul (C.D x) y+mul (C.sign x) (E.D y)

structure TwoOpenProduct (U V W : TwoOpen) where
  left : ChainProduct U.left V.left W.left
  right : ChainProduct U.right V.right W.right
  intersection : ChainProduct U.overlap V.overlap W.overlap
  commL (x y) : W.restrictL.map (left.mul x y) =
    intersection.mul (U.restrictL.map x) (V.restrictL.map y)
  commR (x y) : W.restrictR.map (right.mul x y) =
    intersection.mul (U.restrictR.map x) (V.restrictR.map y)

variable {U V W : TwoOpen}

/-- The Alexander–Whitney product with the Koszul sign for moving a
local cochain across a Čech degree. -/
def TwoOpenProduct.cup (P : TwoOpenProduct U V W) :
    U.carrier →ₗ[ℂ] V.carrier →ₗ[ℂ] W.carrier :=
  LinearMap.mk₂ ℂ (fun x y =>
    (P.left.mul x.1 y.1,P.right.mul x.2.1 y.2.1,
      P.intersection.mul (U.restrictL.map (U.left.sign x.1)) y.2.2+
        P.intersection.mul x.2.2 (V.restrictR.map y.2.1)))
    (by intros; apply Prod.ext (map_add (P.left.mul.flip _) _ _); apply Prod.ext (map_add (P.right.mul.flip _) _ _)
        simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]; abel)
    (by intros; apply Prod.ext (map_smul (P.left.mul.flip _) _ _); apply Prod.ext (map_smul (P.right.mul.flip _) _ _)
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_add])
    (by intros; apply Prod.ext (map_add _ _ _); apply Prod.ext (map_add _ _ _)
        simp only [Prod.fst_add,Prod.snd_add,map_add]; abel)
    (by intros; apply Prod.ext (map_smul _ _ _); apply Prod.ext (map_smul _ _ _)
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add])

theorem TwoOpenProduct.cup_deriv (P : TwoOpenProduct U V W) (x : U.carrier) (y : V.carrier) :
    W.totalD (P.cup x y)=P.cup (U.totalD x) y+P.cup (U.totalSign x) (V.totalD y) := by
  apply Prod.ext
  · exact P.left.deriv _ _
  apply Prod.ext
  · exact P.right.deriv _ _
  simp [TwoOpenProduct.cup,TwoOpen.totalD,TwoOpen.totalSign,P.commL,P.commR,P.intersection.deriv,
    U.left.anti,U.left.invol,U.restrictL.signed,U.restrictL.chain,V.restrictR.chain]
  abel

theorem TwoOpenProduct.cup_overlap (P : TwoOpenProduct U V W)
    (a : U.overlap.space) (b : V.overlap.space) : P.cup (0,0,a) (0,0,b)=0 := by
  simp [TwoOpenProduct.cup]

private theorem remove_chart_parts (U : TwoOpen) {x : U.carrier} (h : U.locallyExact x) :
    ∃ b : U.carrier, ∃ w : U.overlap.space, x = U.totalD b + (0,0,w) := by
  rcases h with ⟨⟨l,hl⟩,⟨r,hr⟩⟩
  refine ⟨(l,r,0),x.2.2-(U.restrictR.map r-U.restrictL.map l),?_⟩
  apply Prod.ext
  · simpa [TwoOpen.totalD] using hl.symm
  · apply Prod.ext
    · simpa [TwoOpen.totalD] using hr.symm
    · simp [TwoOpen.totalD]

/-- Two locally exact classes have exact product in the target complex.
The target may be the twice-twisted Koszul complex, which still has
homology supported on the simultaneous physical zero locus. -/
theorem two_open_product_boundary (U V : TwoOpen) (W : DifferentialBlock)
    (cup : U.carrier →ₗ[ℂ] V.carrier →ₗ[ℂ] W.space)
    (derivation : ∀ x y, W.D (cup x y) =
      cup (U.totalD x) y + cup (U.totalSign x) (V.totalD y))
    (overlap : ∀ a b, cup (0,0,a) (0,0,b)=0)
    (x : U.carrier) (y : V.carrier) (hx : U.totalD x=0) (hy : V.totalD y=0)
    (lx : U.locallyExact x) (ly : V.locallyExact y) : cup x y ∈ LinearMap.range W.D := by
  obtain ⟨b,o,he⟩ := remove_chart_parts U lx
  obtain ⟨c,p,hf⟩ := remove_chart_parts V ly
  let a : U.carrier := (0,0,o)
  have ha : U.totalD a=0 := by
    rw [he,map_add,show U.totalD (U.totalD b)=0 from U.total.square b] at hx
    simpa [a] using hx
  have hs : U.totalD (U.totalSign a)=0 := by
    have h := U.total.anti a
    change U.totalSign (U.totalD a) = -U.totalD (U.totalSign a) at h
    simpa [ha] using h.symm
  refine ⟨cup b y+cup (U.totalSign a) c,?_⟩
  have hleft := derivation b y
  have hright := derivation (U.totalSign a) c
  change _ = _ + cup (U.total.sign (U.total.sign a)) _ at hright
  rw [U.total.invol] at hright
  simp only [hy,map_zero,add_zero] at hleft
  simp only [hs,map_zero,LinearMap.zero_apply,zero_add] at hright
  rw [map_add,hleft,hright,he,map_add,LinearMap.add_apply]
  congr 1
  rw [hf,map_add,overlap,add_zero]

theorem TwoOpenProduct.locally_exact_cup (P : TwoOpenProduct U V W)
    (x : U.carrier) (y : V.carrier) (hx : U.totalD x=0) (hy : V.totalD y=0)
    (lx : U.locallyExact x) (ly : V.locallyExact y) : P.cup x y ∈ LinearMap.range W.totalD :=
  two_open_product_boundary U V W.total P.cup P.cup_deriv P.cup_overlap x y hx hy lx ly

/-- The overlap-overlap contribution to the cup trace vanishes in degree
two of a two-open cover. The pairing of any two locally exact cohomology
classes is consequently zero. -/
theorem two_open_augmentation_pair (U V : TwoOpen) (P : U.carrier →ₗ[ℂ] V.carrier →ₗ[ℂ] ℂ)
    (stokes : ∀ x y, P (U.totalD x) y+P (U.totalSign x) (V.totalD y)=0)
    (overlap : ∀ a b, P (0,0,a) (0,0,b)=0)
    (x : U.carrier) (y : V.carrier) (hx : U.totalD x=0) (hy : V.totalD y=0)
    (lx : U.locallyExact x) (ly : V.locallyExact y) : P x y=0 := by
  obtain ⟨b,o,he⟩ := remove_chart_parts U lx
  obtain ⟨c,p,hf⟩ := remove_chart_parts V ly
  have z : U.totalD (0,0,o)=0 := by
    rw [he,map_add,show U.totalD (U.totalD b)=0 from U.total.square b] at hx
    simpa using hx
  have hs : U.totalD (U.totalSign (0,0,o)) = 0 := by
    have hσ := U.total.anti (0,0,o)
    change U.totalSign (U.totalD (0,0,o)) = -U.totalD (U.totalSign (0,0,o)) at hσ
    simpa [z] using hσ.symm
  have hL := stokes b y
  have hR := stokes (U.totalSign (0,0,o)) c
  change _ + P (U.total.sign (U.total.sign (0,0,o))) _ = _ at hR
  rw [U.total.invol] at hR
  simp only [hy,map_zero,add_zero] at hL
  simp only [hs,map_zero,LinearMap.zero_apply,zero_add] at hR
  rw [he,map_add,LinearMap.add_apply,hL,zero_add,hf,map_add,hR,overlap,add_zero]

end Baxter.XYZ.Cech
