/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechLaurent

/-! Restriction of the full product-cover differential to the diagonal
path between the two simultaneous spin charts. -/
noncomputable section
namespace Baxter.XYZ.Cech

def vertexCell (v : List Bool) : List (Option Bool) := v.map some

def edgeCell (pre post : List Bool) : List (Option Bool) := vertexCell pre ++ none :: vertexCell post

theorem chartCoefficient_vertex_d (as : List Axis) (v : (monomialCube as).space) (bs : List Bool) :
    chartCoefficient as (vertexCell bs) ((monomialCube as).D v)=0 := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs => cases b <;> exact ih _ bs

theorem chartCoefficient_edge_d (as : List Axis) (v : (monomialCube as).space) (pre post : List Bool) :
    chartCoefficient as (edgeCell pre post) ((monomialCube as).D v) =
      chartCoefficient as (vertexCell (pre++true::post)) v -
        chartCoefficient as (vertexCell (pre++false::post)) v := by
  induction as generalizing pre with
  | nil => change 0=v-v; rw [sub_self]
  | cons a as ih =>
    cases pre with
    | nil =>
      change chartCoefficient as (vertexCell post)
          (v.val.2.1 - v.val.1 - (monomialCube as).D v.val.2.2) =
        chartCoefficient as (vertexCell post) v.val.2.1 - chartCoefficient as (vertexCell post) v.val.1
      rw [map_sub,map_sub,chartCoefficient_vertex_d,sub_zero]
    | cons b pre => cases b <;> exact ih _ pre

theorem sample_edge_d {n : ℕ} (d : LaurentIndex n) (v : (laurentColumn d).space) (pre post : List Bool) :
    sample d (edgeCell pre post) ((laurentColumn d).D v) =
      sample d (vertexCell (pre++true::post)) v - sample d (vertexCell (pre++false::post)) v := by
  ext k
  exact chartCoefficient_edge_d (axesAt d k) (v k) pre post

/-- Coefficient of a cochain along the coordinate-ordered path from the
all-finite to the all-reciprocal chart on the common torus. -/
def pathRestriction {n : ℕ} (d : LaurentIndex n) (pre : List Bool) :
    (m : ℕ) → (laurentColumn d).space →ₗ[ℂ] Laurent (Fin n)
  | 0 => 0
  | m+1 => sample d (edgeCell pre (List.replicate m false)) + pathRestriction d (pre++[true]) m

theorem pathRestriction_d {n : ℕ} (d : LaurentIndex n) (v : (laurentColumn d).space)
    (pre : List Bool) (m : ℕ) :
    pathRestriction d pre m ((laurentColumn d).D v) =
      sample d (vertexCell (pre++List.replicate m true)) v -
        sample d (vertexCell (pre++List.replicate m false)) v := by
  induction m generalizing pre with
  | zero => simp [pathRestriction]
  | succ m ih =>
    rw [pathRestriction,LinearMap.add_apply,sample_edge_d,ih]
    simp only [List.append_assoc,List.singleton_append,List.replicate_succ]
    abel

end Baxter.XYZ.Cech
