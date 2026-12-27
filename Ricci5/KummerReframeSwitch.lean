import Ricci5.KummerReframeRecord

/-! # Switching affine charts without discarding the mixed components -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reframe

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix
open CapScale (dilate)
open BaseMetric (lateral height)
open CapLens (frame)
variable {x y : E} {f g : C2 → C2} {A B : C2 →L[ℝ] C2} {p q : C2} {b : Tip} {d i : Bool}
    {s t u v a r : ℝ} {z : Y}

open CapRead (realPoint site entry)
open Outside (Stem Above ρ)
variable [FlatShape] {U : Tensor} {c c' : Arc}

theorem other_mem (h : p ∈ affineDomain) (e : p.1 ≠ 0) : affineChange p ∈ affineDomain :=
  (radiusSq_change e).trans_lt h

theorem other_point (h : p ∈ affineDomain) (e : p.1 ≠ 0) (b : Tip) (d : Bool) (u : ℝ) :
    realPoint b d p u = realPoint b (!d) (affineChange p) u := by
  cases d
  · exact (CapRead.other b h e u).2
  have f : (affineChange p).1 ≠ 0 := inv_ne_zero e
  have a := (CapRead.other b (other_mem h e) f u).2
  rw [affineChange_twice e] at a
  exact a.symm

theorem switch_jac (h : p ∈ affineDomain) (e : p.1 ≠ 0) (k : u ∈ c.map.target)
    (b : Tip) (d : Bool) :
    (site b d c).jac (site b (!d) c) (realPoint b d p u) =
      lift (fderiv ℝ affineChange p) := by
  have m := entry b d h k
  have n := entry b (!d) (other_mem h e) k
  rw [←other_point h e b d u] at n
  let A := site b d c
  let B := site b (!d) c
  let P := realPoint b d p u
  have f := (A.source _).mp m
  have g := (B.source _).mp n
  have a := A.plane.map_source f.1
  have y : A.plane.symm (A.plane P.1) ∈ B.plane.source := by rw [A.plane.left_inv f.1]; exact g.1
  have w : A.change B =ᶠ[𝓝 (A.plane P.1)] capChange d (!d) :=
    (@cap_chart_formula _ b b d (!d) (CapRead.nonempty _ _) (CapRead.nonempty _ _) _ a y).2.2
  have l : A.plane P.1 = p := A.plane.right_inv (by rw [CapRead.site_target]; exact h)
  have v : capChange d (!d) = affineChange := by funext x; cases d <;> simp [capChange]
  have s := (affineChange_analytic e).differentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro x
  rw [BaseMetric.split_jac m n,w.fderiv_eq,l,v,(s.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem switch (h : 0 < a) (m : dilate a p ∈ affineDomain) (e : p.1 ≠ 0)
    (b : Tip) (d : Bool) (U : Tensor) (t u : ℝ) :
    record a b d U t u p =
      assign (lift (fderiv ℝ affineChange p)) (record a b (!d) U t u (affineChange p)) := by
  have q : (dilate a p).1 ≠ 0 := e
  rw [record,record,compare m (other_mem m q) (other_point m q b d u),
    switch_jac m q (arc_at u).choose_spec,←assign_comp,←assign_comp,←size_eq,←size_eq,swap_jac h e,swap]

end Ricci5.Reframe
