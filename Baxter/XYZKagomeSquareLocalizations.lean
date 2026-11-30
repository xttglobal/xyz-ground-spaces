/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeSquareExcision
import Mathlib.Algebra.Group.Submonoid.Membership

/-! The simultaneous two-open square of a module and its Koszul
differential, made using the module localizations. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {R : Type*} [CommRing R]
variable {M U W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U]
  [AddCommGroup W] [Module R W]

/-- The factors in S are already invertible on U, so localizing U at
S ⊔ T amounts to localizing at T. -/
private theorem remove_units (S T : Submonoid R) (i : M →ₗ[R] U) (p : U →ₗ[R] W)
    [IsLocalizedModule S i] [IsLocalizedModule (S ⊔ T) p] : IsLocalizedModule T p where
  map_units t := IsLocalizedModule.map_units (S:=S ⊔ T) p ⟨t.val,Submonoid.mem_sup_right t.property⟩
  surj w := by
    obtain ⟨⟨b,r⟩,hb⟩ := IsLocalizedModule.surj (S ⊔ T) p w
    obtain ⟨s,hs,t,ht,he⟩ := Submonoid.mem_sup.mp r.property
    have bij := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units i ⟨s,hs⟩)
    obtain ⟨a,ha⟩ := bij.surjective b
    change s • a=b at ha
    refine ⟨⟨a,⟨t,ht⟩⟩,?_⟩
    apply IsLocalizedModule.smul_injective p (⟨s,Submonoid.mem_sup_left hs⟩ : ↥(S ⊔ T))
    change s • (t • w)=s • p a
    rw [←mul_smul,he,←map_smul,ha]
    exact hb
  exists_of_eq := by
    intro x y h
    obtain ⟨r,hr⟩ := IsLocalizedModule.exists_of_eq (S:=S ⊔ T) h
    obtain ⟨s,hs,t,ht,he⟩ := Submonoid.mem_sup.mp r.property
    refine ⟨⟨t,ht⟩,?_⟩
    apply IsLocalizedModule.smul_injective i (⟨s,hs⟩ : S)
    change s • (t • x)=s • (t • y)
    rw [←mul_smul,←mul_smul,he]
    exact hr

abbrev toLeft (S : Submonoid R) (M : Type*) [AddCommGroup M] [Module R M] :=
  LocalizedModule.mkLinearMap S M

abbrev fromLeft (S T : Submonoid R) (M : Type*) [AddCommGroup M] [Module R M] :=
  LocalizedModule.liftOfLE (M:=M) S (S ⊔ T) le_sup_left

abbrev fromRight (S T : Submonoid R) (M : Type*) [AddCommGroup M] [Module R M] :=
  LocalizedModule.liftOfLE (M:=M) T (S ⊔ T) le_sup_right

private theorem left_localized (S T : Submonoid R) : IsLocalizedModule T (fromLeft S T M) :=
  remove_units S T (toLeft S M) (fromLeft S T M)

private theorem right_localized (S T : Submonoid R) : IsLocalizedModule S (fromRight S T M) := by
  letI : IsLocalizedModule (T ⊔ S) (fromRight S T M) := sup_comm S T ▸
    (inferInstance : IsLocalizedModule (S ⊔ T) (fromRight S T M))
  exact remove_units T S (toLeft T M) (fromRight S T M)

abbrev localizedEnd (S : Submonoid R) (d : M →ₗ[R] M) :=
  IsLocalizedModule.map S (toLeft S M) (toLeft S M) d

private theorem fromTo_comm (S T : Submonoid R) (d : M →ₗ[R] M) :
    (fromLeft S T M).comp (localizedEnd S d)=(localizedEnd (S ⊔ T) d).comp (fromLeft S T M) := by
  letI := right_localized (M:=M) S T
  apply IsLocalizedModule.linearMap_ext S (toLeft S M) (fromRight S T M)
  ext x
  change fromLeft S T M (localizedEnd S d (toLeft S M x))=
    localizedEnd (S ⊔ T) d (fromLeft S T M (toLeft S M x))
  simp only [localizedEnd,fromLeft,toLeft,LocalizedModule.liftOfLE,IsLocalizedModule.map_apply,
    IsLocalizedModule.liftOfLE_apply]

private theorem fromTo_comm_right (S T : Submonoid R) (d : M →ₗ[R] M) :
    (fromRight S T M).comp (localizedEnd T d)=(localizedEnd (S ⊔ T) d).comp (fromRight S T M) := by
  letI := left_localized (M:=M) S T
  apply IsLocalizedModule.linearMap_ext T (toLeft T M) (fromLeft S T M)
  ext x
  change fromRight S T M (localizedEnd T d (toLeft T M x))=
    localizedEnd (S ⊔ T) d (fromRight S T M (toLeft T M x))
  simp only [localizedEnd,fromRight,toLeft,LocalizedModule.liftOfLE,IsLocalizedModule.map_apply,
    IsLocalizedModule.liftOfLE_apply]

/-- The canonical localization square is acyclic on every chart where
the rows and the two principal denominators cover the support. -/
theorem localized_koszul_excision (rows : List R) (u v : R)
    (unit : ∀ n m : ℕ, LocalKoszul.generated rows ⊔ Ideal.span {u^n,v^m}=⊤)
    (x : (LocalKoszul.complex R rows).V)
    (y : LocalizedModule (Submonoid.powers u) (LocalKoszul.complex R rows).V)
    (z : LocalizedModule (Submonoid.powers v) (LocalKoszul.complex R rows).V)
    (w : LocalizedModule (Submonoid.powers u ⊔ Submonoid.powers v) (LocalKoszul.complex R rows).V) :
    let S := Submonoid.powers u
    let T := Submonoid.powers v
    let d := (LocalKoszul.complex R rows).D
    let i := toLeft S (LocalKoszul.complex R rows).V
    let j := toLeft T (LocalKoszul.complex R rows).V
    let p := fromLeft S T (LocalKoszul.complex R rows).V
    let q := fromRight S T (LocalKoszul.complex R rows).V
    d x=0 → localizedEnd S d y=i x → localizedEnd T d z=j x →
    localizedEnd (S ⊔ T) d w=p y-q z →
    ∃ A B E F, d A=x ∧ i A-localizedEnd S d B=y ∧ j A-localizedEnd T d E=z ∧
      q E-p B+localizedEnd (S ⊔ T) d F=w := by
  dsimp only
  let S := Submonoid.powers u
  let T := Submonoid.powers v
  let d := (LocalKoszul.complex R rows).D
  letI := left_localized (M:=(LocalKoszul.complex R rows).V) S T
  letI := right_localized (M:=(LocalKoszul.complex R rows).V) S T
  let M := (LocalKoszul.complex R rows).V
  apply koszul_square_exact rows u v unit (toLeft S M) (toLeft T M) (fromLeft S T M) (fromRight S T M)
    (localizedEnd S d) (localizedEnd T d) (localizedEnd (S ⊔ T) d)
  · exact (IsLocalizedModule.liftOfLE_comp S (S ⊔ T) le_sup_left (toLeft S M) (toLeft (S ⊔ T) M)).trans
      (IsLocalizedModule.liftOfLE_comp T (S ⊔ T) le_sup_right (toLeft T M) (toLeft (S ⊔ T) M)).symm
  · exact (IsLocalizedModule.map_comp S _ _ d).symm
  · exact (IsLocalizedModule.map_comp T _ _ d).symm
  · exact fromTo_comm S T d
  · exact fromTo_comm_right S T d

end Baxter.XYZ.Cech
