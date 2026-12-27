import Ricci5.KummerCanvasSlice

/-! # Linear transport of the entire spatial jet between the two frame conventions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Residual

def unpack (g : Jet Space5) : Jet Room :=
  (Relabel.twist tangent g.val,
    slot3 p y z => g.d (tangent p) (tangent y) (tangent z),
    slot4 p q y z => g.dd (tangent p) (tangent q) (tangent y) (tangent z))

def transform : Jet Space5 →L[ℝ] Jet Room := LinearMap.toContinuousLinearMap {
  toFun := unpack
  map_add' := by
    intro g h
    apply jet_ext <;> intros <;> rfl
  map_smul' := by
    intro l g
    apply jet_ext <;> intros <;> rfl }

theorem transform_eq (k : ∀ c, Smooth T (V c) z) :
    transform (layer V z) = sample V z := by
  have h := carries k
  exact jet_ext (fun x y => (h.base x y).symm)
    (fun t x y => (h.first t x y).symm) (fun p t x y => (h.second p t x y).symm)

theorem mild_sample (k : Fraction α) (m : z ∈ slab T) (d : ∀ c, Second T α (V c) z) :
    Mild T α (sample V) z := by
  have e : ∀ᶠ y in 𝓝[slab T] z, ∀ c, Smooth T (V c) y :=
    eventually_all.mpr fun c => (d c).smooth
  exact ((mild_layer k m d).comp (f:=transform) transform.contDiff.contDiffAt).congr m
    (e.mono fun _ h => transform_eq h)

def storeForm : Form Room →L[ℝ] Fibre := LinearMap.toContinuousLinearMap {
  toFun := encode
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

theorem store_apply (M : Form Room) : storeForm M = encode M := rfl

end Ricci5.Canvas
