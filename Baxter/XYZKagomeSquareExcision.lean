/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeAugmentedExcision
import Baxter.XYZKagomeKoszulExcision

/-! Excision for the physical Koszul rows after inverting the two chart
denominators. The local homotopies commute with both restriction maps. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {R : Type*} [CommRing R]
variable {M U V W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private theorem extend_null (u : R) (i : M →ₗ[R] U) [IsLocalizedModule.Away u i]
    (d H : M →ₗ[R] M) (du : U →ₗ[R] U) (ci : i.comp d=du.comp i) (r : R)
    (null : ∀ x, d (H x)+H (d x)=r • x) :
    let K := IsLocalizedModule.map (Submonoid.powers u) i i H
    ∀ y, du (K y)+K (du y)=r • y := by
  let K := IsLocalizedModule.map (Submonoid.powers u) i i H
  have he : du.comp K + K.comp du = r • LinearMap.id := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers u) i i
    ext x
    change du (K (i x))+K (du (i x))=r • i x
    have hci (b : M) : du (i b)=i (d b) := (LinearMap.congr_fun ci b).symm
    simp only [K,IsLocalizedModule.map_apply,hci]
    rw [←map_add,null,map_smul]
  exact LinearMap.congr_fun he

private theorem extend_square (u v : R) (i : M →ₗ[R] U) (j : M →ₗ[R] V)
    (p : U →ₗ[R] W) (q : V →ₗ[R] W) [IsLocalizedModule.Away u i] [IsLocalizedModule.Away v j]
    [IsLocalizedModule.Away v p] [IsLocalizedModule.Away u q]
    (comm : p.comp i=q.comp j) (H : M →ₗ[R] M) :
    let K := IsLocalizedModule.map (Submonoid.powers u) i i H
    let L := IsLocalizedModule.map (Submonoid.powers v) j j H
    let G := IsLocalizedModule.map (Submonoid.powers u) q q L
    p.comp K=G.comp p := by
  apply IsLocalizedModule.linearMap_ext (Submonoid.powers u) i q
  ext x
  change p (IsLocalizedModule.map _ i i H (i x))=IsLocalizedModule.map _ q q _ (p (i x))
  have hc (a : M) : p (i a)=q (j a) := LinearMap.congr_fun comm a
  simp only [IsLocalizedModule.map_apply,hc]

private theorem combineScalars {T : Type*} [AddCommGroup T] [Module R T] (a b u v : R) (n m : ℕ) (t : T) :
    a • (u^n • t)+b • (v^m • t)+(1-a*u^n-b*v^m) • t=t := by
  rw [←mul_smul,←mul_smul,←add_smul,←add_smul,show a*u^n+b*v^m+(1-a*u^n-b*v^m)=1 by ring,one_smul]

/-- A common Koszul homotopy for the two powers permits excision on a
module independently of its chosen exterior coordinates. -/
theorem endomorphism_square_exact (d : M →ₗ[R] M) (u v : R)
    (bezout : ∀ n m : ℕ,∃ a b : R,∃ H : M →ₗ[R] M,∀ t,d (H t)+H (d t)=(1-a*u^n-b*v^m) • t)
    (i : M →ₗ[R] U) (j : M →ₗ[R] V)
    (p : U →ₗ[R] W) (q : V →ₗ[R] W) [IsLocalizedModule.Away u i] [IsLocalizedModule.Away v j]
    [IsLocalizedModule.Away v p] [IsLocalizedModule.Away u q]
    (du : U →ₗ[R] U) (dv : V →ₗ[R] V) (dw : W →ₗ[R] W)
    (comm : p.comp i=q.comp j) (ci : i.comp d=du.comp i) (cj : j.comp d=dv.comp j)
    (cp : p.comp du=dw.comp p) (cq : q.comp dv=dw.comp q)
    (x : M) (y : U) (z : V) (w : W) (hx : d x=0) (hy : du y=i x) (hz : dv z=j x) (hw : dw w=p y-q z) :
    ∃ A B E F, d A=x ∧ i A-du B=y ∧ j A-dv E=z ∧ q E-p B+dw F=w := by
  obtain ⟨n,A,E,hdA,hiA,hjA,hqE⟩ := square_power_primitive u i j p q d du dv dw comm ci cq x y z w hy hw
  have hn : dw (-w)=q z-p y := by rw [map_neg,hw,neg_sub]
  obtain ⟨m,A',B,hdA',hjA',hiA',hpB⟩ :=
    square_power_primitive v j i q p d dv du dw comm.symm cj cp x z y (-w) hz hn
  obtain ⟨a,b,H,hH⟩ := bezout n m
  let K := IsLocalizedModule.map (Submonoid.powers u) i i H
  let L := IsLocalizedModule.map (Submonoid.powers v) j j H
  let G := IsLocalizedModule.map (Submonoid.powers u) q q L
  let r := 1-a*u^n-b*v^m
  have hK : ∀ t,du (K t)+K (du t)=r • t := extend_null u i d H du ci r hH
  have hL : ∀ t,dv (L t)+L (dv t)=r • t := extend_null v j d H dv cj r hH
  have hG : ∀ t,dw (G t)+G (dw t)=r • t := extend_null u q dv L dw cq r hL
  have hP (t) : p (K t)=G (p t) := LinearMap.congr_fun (extend_square u v i j p q comm H) t
  have hX : d (H x)=r • x := by simpa [hx,r] using hH x
  have hY : i (H x)+du (K y)=r • y := by simpa [hy,K,add_comm] using hK y
  have hZ : j (H x)+dv (L z)=r • z := by simpa [hz,L,add_comm] using hL z
  have hW : -q (L z)+p (K y)+dw (G w)=r • w := by
    rw [←hG,hw,map_sub,hP,show q (L z)=G (q z) from (IsLocalizedModule.map_apply _ q q L z).symm]
    abel
  refine ⟨a • A+b • A'+H x,b • B-K y,a • E-L z,G w,?_,?_,?_,?_⟩
  · rw [map_add,map_add,map_smul,map_smul,hdA,hdA',hX]
    exact combineScalars a b u v n m x
  · refine Eq.trans ?_ (combineScalars a b u v n m y)
    rw [←hY,←hiA,←hiA',map_add,map_add,map_sub,map_smul,map_smul,map_smul,smul_sub]
    abel
  · refine Eq.trans ?_ (combineScalars a b u v n m z)
    rw [←hZ,←hjA,←hjA',map_add,map_add,map_sub,map_smul,map_smul,map_smul,smul_sub]
    abel
  · refine Eq.trans ?_ (combineScalars a b u v n m w)
    rw [←hW,←hqE,map_sub,map_sub,map_smul,map_smul,hpB,smul_neg,smul_neg]
    abel

/-- If the physical rows and powers of the two denominators generate the
unit ideal, every closed cochain in the augmented restriction square has a primitive. -/
theorem koszul_square_exact (rows : List R) (u v : R)
    (unit : ∀ n m : ℕ, LocalKoszul.generated rows ⊔ Ideal.span {u^n,v^m}=⊤)
    (i : (LocalKoszul.complex R rows).V →ₗ[R] U) (j : (LocalKoszul.complex R rows).V →ₗ[R] V)
    (p : U →ₗ[R] W) (q : V →ₗ[R] W) [IsLocalizedModule.Away u i] [IsLocalizedModule.Away v j]
    [IsLocalizedModule.Away v p] [IsLocalizedModule.Away u q]
    (du : U →ₗ[R] U) (dv : V →ₗ[R] V) (dw : W →ₗ[R] W)
    (comm : p.comp i=q.comp j)
    (ci : i.comp (LocalKoszul.complex R rows).D=du.comp i)
    (cj : j.comp (LocalKoszul.complex R rows).D=dv.comp j)
    (cp : p.comp du=dw.comp p) (cq : q.comp dv=dw.comp q)
    (x : (LocalKoszul.complex R rows).V) (y : U) (z : V) (w : W)
    (hx : (LocalKoszul.complex R rows).D x=0) (hy : du y=i x) (hz : dv z=j x) (hw : dw w=p y-q z) :
    ∃ A B E F, (LocalKoszul.complex R rows).D A=x ∧ i A-du B=y ∧ j A-dv E=z ∧ q E-p B+dw F=w := by
  exact endomorphism_square_exact _ u v (fun n m => LocalKoszul.bezout_homotopy rows u v n m (unit n m))
    i j p q du dv dw comm ci cj cp cq x y z w hx hy hz hw

end Baxter.XYZ.Cech
