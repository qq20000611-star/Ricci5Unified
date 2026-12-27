import Ricci5.KummerMotionCutoff
import DifferentialGeometry.Analysis.ODE.Flow.Planar.ConstantOutsideCompactFlow

/-! # Complete auxiliary orbits of a local smooth spacetime velocity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

structure Orbits (V : Z → Z) where
  go : ℝ → Z → Z
  init : ∀ z, go 0 z = z
  add : ∀ s t z, go t (go s z) = go (s+t) z
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Z => go p.1 p.2)
  deriv : ∀ t z, HasDerivAt (fun u => go u z) (V (go t z)) t
  time : ∀ t z, (go t z).1 = t + z.1

theorem orbits (V : Z → Z) (u : ContDiff ℝ ∞ V) (c : HasCompactSupport (fun x => V x - tau))
    (a : ∀ y, (V y).1 = 1) : Nonempty (Orbits V) := by
  obtain ⟨D,d,e,s,b,_⟩ := DifferentialGeometry.Analysis.exists_smoothFlow_of_eq_const_off_compact
    u tau c
  refine ⟨⟨fun t z => D t z,fun z => by rw [s]; rfl,fun i j z => by rw [b]; rfl,d,
    fun t z => e z t,fun t z => ?_⟩⟩
  let f (t : ℝ) := (D t z).1 - t
  have r (u) : HasDerivAt f 0 u := by
    have w : HasDerivAt (fun v => (D v z).1) (V (D u z)).1 u :=
      (ContinuousLinearMap.fst ℝ ℝ Space5).hasFDerivAt.comp_hasDerivAt u (e z u)
    rw [a] at w
    exact (w.sub (hasDerivAt_id' u)).congr_deriv (sub_self _)
  have w := is_const_of_deriv_eq_zero (fun x => (r x).differentiableAt) (fun x => (r x).deriv) t 0
  change (D t z).1 - t = (D 0 z).1 - 0 at w
  rw [s,sub_zero] at w
  exact sub_eq_iff_eq_add'.mp w

end Ricci5.Motion
