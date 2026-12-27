import Ricci5.KummerCapReadOverlap

/-! # Lift-independent values and a smooth cutoff on the whole resolution chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

variable [FlatShape] {W V U : Tensor} {P : FiveManifold}

def get (b : Tip) (d : Bool) (a : Arc) (W : Tensor) (P : FiveManifold) (t : ℝ) :=
  block ((site b d a).pick P (W (t,P)))

theorem compare (m : P ∈ (site b d a).chart.source) (n : P ∈ (site b d' a').chart.source)
    (W : Tensor) (t : ℝ) (i j : C2) :
    get b d a W P t i j = get b d' a' W P t
      (fderiv ℂ (capChange d d') ((site b d a).plane P.1) i)
      (fderiv ℂ (capChange d d') ((site b d a).plane P.1) j) := by
  let u := (site b d' a').pick P (W (t,P))
  have e := Site.pick_convert m n u
  rw [show ((site b d' a').pick P).symm u = W (t,P) from
    ((site b d' a').pick P).symm_apply_apply _] at e
  rw [get,block_eq,e,assign_value,jac m n,jac m n]
  rfl

theorem own (m : p ∈ affineDomain) (h : r ∈ a.map.target) (j : s ∈ a'.map.target)
    (b : Tip) (d : Bool) (W : Tensor) (t : ℝ) (g : Circle.exp r = Circle.exp s) :
    get b d a W (realPoint b d p r) t = get b d a' W (realPoint b d p s) t := by
  have e : realPoint b d p r = realPoint b d p s := Prod.ext rfl g
  have k := entry b d m j
  rw [←e] at k ⊢
  apply ContinuousLinearMap.ext
  intro i
  apply ContinuousLinearMap.ext
  intro l
  rw [compare (entry b d m h) k]
  have f : capChange d d = id := by funext x; simp [capChange]
  rw [f,fderiv_id]
  rfl

def field (S : ℝ) (b : Tip) (W : Tensor) (t r : ℝ) (d : Bool) (p : C2) :=
  keep S p • get b d (arc_at r).choose W (realPoint b d p r) t

theorem outside (s : Collar.Fits S) (m : p ∉ affineDomain) (b : Tip) (W : Tensor) (t r : ℝ)
    (d : Bool) : field S b W t r d p = 0 := by
  rw [field,(off s m).self_of_nhds,zero_smul]

end Ricci5.CapRead
