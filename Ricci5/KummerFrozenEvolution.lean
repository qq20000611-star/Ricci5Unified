import Ricci5.KummerFrozenCompatibility
import Ricci5.KummerFrozenFeedback

/-! # Equivalence between the global atlas equation and the product heat operator at the actual period -/
set_option maxHeartbeats 230000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Frozen

open Kummer Kummer.AxisHeat Kummer.Residual
open ProductAtlas AtlasHeat Parametrix
open HeatGauge (eu)
open ALE (Spin)
open Collar (Fits)
open BaseMetric (period reference lateral height)
variable [FlatShape] {T S α t : ℝ} {v : Spin} {x : E} {u : Space5} {z : Y}
  {a b : Site} {U W F : Tensor} {f : BaseMetric.Path}

open SliceHeat
variable {s : Fits S} {p : ℝ × FiveManifold} {R : Tensor → Tensor} {g : G}

namespace Strip
variable (d : Strip S T α f)
include d

def Evolves (s : Fits S) (T : ℝ) (f : BaseMetric.Path) (F W : Tensor) :=
  ∀ (a : Site) t x, t ∈ Icc 0 T → x ∈ a.chart.source →
    ProductAtlas.action (model s (f t x.2)) W a T t (a.chart x) = a.pick x (F (t,x))

theorem eval (m : p ∈ (d.frame a).map.source) (j : At T (d.frame a) W p) :
    (d.frame a).op T W p = (a.pick p.2).symm
      (ProductAtlas.action (model d.fits (f p.1 p.2.2)) W a T p.1 (a.chart p.2)) := by
  rw [d.atPoint m]
  have e : ∀ c, Smooth T (a.take W c) (p.1,a.chart p.2) := j
  exact ProductAtlas.local_op (T:=T) (p:=p) (W:=W) (a:=a)
    (U:=model d.fits (f p.1 p.2.2)) e

theorem solves_iff : d.atlas.Solves F W ↔
    RegularField T α W ∧ Evolves d.fits T f F W := by
  constructor
  · intro g
    refine ⟨d.classical_iff.mp g.regular,fun a t x m n => ?_⟩
    have j : (t,x) ∈ zone T FiveManifold := ⟨m,trivial⟩
    have k : (t,x) ∈ (d.frame a).map.source := (d.frame a).source.mpr n
    have e := g.equation _ (d.mem a) _ j k
    rw [d.eval k (d.atlas.classical g.regular (d.mem a) j k)] at e
    exact (a.pick x).symm_apply_eq.mp e
  rintro ⟨u,g⟩
  have l := d.classical_iff.mpr u
  refine ⟨l,?_⟩
  rintro _ ⟨a,rfl⟩ ⟨t,x⟩ m n
  rw [d.eval n (d.atlas.classical l (d.mem a) m n)]
  exact (a.pick x).symm_apply_eq.mpr (g a t x m.1 ((d.frame a).source.mp n))

end Strip

end Ricci5.Frozen
