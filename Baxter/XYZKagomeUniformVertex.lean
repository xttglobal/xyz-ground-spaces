/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechCellKoszul
import Baxter.XYZKagomeRefinementSymbols
import Baxter.XYZKagomeCechPath
import Baxter.XYZKagomeArraySquare
import Baxter.XYZCechTotal
import Baxter.XYZKagomeCechColumns

/-! Polynomial representatives of the signed exterior coefficients of a
total cycle on either of the two simultaneous spin charts. -/
noncomputable section
namespace Baxter.XYZ.Cech
open MvPolynomial LocalKoszul

variable {n k x y : ℕ} (e : Fin n ≃ Edge x y)

def uniformCell (s : Bool) : Fin n → Option Bool := fun _ => some s

private theorem sign_regular (s : Bool) (a : cellSemigroup (uniformCell (n:=n) s)) (i : Fin n) :
    0 ≤ if s then -(a.val i) else a.val i := by
  have h := a.property i
  cases s <;> simp_all [uniformCell]

def vertexExponent (s : Bool) : cellSemigroup (uniformCell (n:=n) s) →+ (Edge x y →₀ ℕ) := by
  letI : Fintype (Edge x y) := Fintype.ofEquiv (Fin n) e
  exact {
    toFun := fun a => Finsupp.equivFunOnFinite.symm (fun j => (if s then -a.val (e.symm j) else a.val (e.symm j)).toNat)
    map_zero' := by ext j; cases s <;> simp
    map_add' := fun a b => by
      ext j
      have ha := sign_regular s a (e.symm j)
      have hb := sign_regular s b (e.symm j)
      cases s <;> simp_all <;> omega }

def vertexPolynomial (s : Bool) : cellRing (uniformCell (n:=n) s) →ₐ[ℂ] ChartRing x y where
  __ := AddMonoidAlgebra.mapDomainRingHom ℂ (vertexExponent e s)
  commutes' r := by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 r)=AddMonoidAlgebra.single 0 r
    rw [AddMonoidAlgebra.mapDomain_single,map_zero]

theorem vertexPolynomial_single (s : Bool) (a : cellSemigroup (uniformCell (n:=n) s)) (r : ℂ) :
    vertexPolynomial e s (AddMonoidAlgebra.single a r)=AddMonoidAlgebra.single (vertexExponent e s a) r :=
  AddMonoidAlgebra.mapDomain_single

theorem vertexPolynomial_embedding (s : Bool) (a : cellRing (uniformCell (n:=n) s)) :
    chartLaurentMap e s (vertexPolynomial e s a)=cellEmbedding (uniformCell s) a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r =>
    rw [vertexPolynomial_single,chartLaurent_single]
    have eq : chartExponent e s (vertexExponent e s a)=a.val := by
      funext i
      have h := sign_regular s a i
      cases s <;> simp_all [chartExponent,vertexExponent]
    simp [eq,cellEmbedding]

theorem vertexPolynomial_coordinates (s : Bool) (p : ChartRing x y) :
    vertexPolynomial e s (cellCoordinates e (uniformCell s) p)=p := by
  have h : (vertexPolynomial e s).comp (cellCoordinates e (uniformCell s))=AlgHom.id ℂ (ChartRing x y) := by
    apply MvPolynomial.algHom_ext
    intro j
    change vertexPolynomial e s ((aeval _) (X j))=X j
    rw [aeval_X,vertexPolynomial_single]
    change AddMonoidAlgebra.single _ (1:ℂ)=AddMonoidAlgebra.single (Finsupp.single j 1) 1
    congr 1
    ext l
    by_cases hl : l=j
    · subst l
      cases s <;> simp [vertexExponent,cellVariableExponent,cellChoice,uniformCell]
    · have h' : e.symm l≠e.symm j := e.symm.injective.ne hl
      cases s <;> simp [vertexExponent,cellVariableExponent,cellChoice,uniformCell,hl,h',Pi.single_eq_of_ne]
  exact DFunLike.congr_fun h p

theorem uniformCell_list (s : Bool) :
    List.ofFn (uniformCell (n:=n) s)=vertexCell (List.replicate n s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,List.replicate_succ]; exact congrArg (List.cons (some s)) ih

theorem affineSample_vertex_d (s : Bool) (d : LaurentIndex n) (v : (laurentColumn d).space) :
    affineSample (uniformCell s) d ((laurentColumn d).D v)=0 := by
  change trivializeCell d _ _ = 0
  rw [←(trivializeCell d _).map_zero]
  apply congrArg (trivializeCell d _)
  apply Subtype.ext
  change sample d (List.ofFn (uniformCell s)) ((laurentColumn d).D v)=0
  rw [uniformCell_list]
  ext j
  exact chartCoefficient_vertex_d _ (v j) _

variable (index : Fin k ≃ (Cell x y × Bool) × Bool)

def vertexExterior (s : Bool) (z : ℂ) (a : (physicalSubsetRows e index z).family) :
    ExteriorArray k (ChartRing x y) := fun t => vertexPolynomial e s (affineExterior e index (uniformCell s) z a t)

theorem vertex_cycle (s : Bool) (z : ℂ) {q : ℤ} (v : (physicalColumns e index z).totalCycles q) (p : ℕ) :
    arrayD (fun i => chartFaceRow z (fun _ => s) (index i).1 (index i).2)
      (vertexExterior e index s z (v.val (p+1)))=0 := by
  let c := uniformCell (n:=n) s
  let K := physicalSubsetRows e index z
  have h : affineExterior e index c z (K.boundary (v.val (p+1)))=0 := by
    funext S
    let d := spinTwist e index S
    have eq : (-1:ℂ)^p • (laurentColumn d).D (v.val p S)+K.boundary (v.val (p+1)) S=0 :=
      congrFun (congrFun v.property.2 p) S
    have f := congrArg (affineSample c d) eq
    rw [map_add,map_smul,affineSample_vertex_d,smul_zero,zero_add,map_zero] at f
    exact f
  rw [affineExterior_boundary] at h
  have row : (vertexPolynomial e s).toRingHom ∘ cellRows e c index z=
      fun i => chartFaceRow z (fun _ => s) (index i).1 (index i).2 := by
    funext i
    change vertexPolynomial e s (cellCoordinates e c _) = _
    rw [vertexPolynomial_coordinates]
    have hc : cellChoice c ∘ e.symm=fun _ => s := by funext j; cases s <;> simp [c,uniformCell,cellChoice]
    rw [hc]
  have H := arrayD_map (vertexPolynomial e s).toRingHom (cellRows e c index z) (affineExterior e index c z (v.val (p+1)))
  rw [h,row] at H
  exact H.symm.trans (by funext S; exact map_zero _)

end Baxter.XYZ.Cech
