import Ricci5.KummerSpatialTransport

/-! # Trace, divergence and Lichnerowicz contractions are unchanged by spatial relabelling -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {G H : X → Form X} {B : X → Sharp X} {p : X}

variable {c : Change X} {g h r s : Jet X} {b d : Sharp X} {I : Type*} [Fintype I]

variable (e : c.Pulls g h) (m : g.Metric b) (n : h.Metric d) (t : c.Pulls r s)
include e m n t

omit [FiniteDimensional ℝ X] in
theorem pull_trace (f : Frame X I) : f.trace d s.val = f.trace b r.val := by
  rw [f.independent (c.moved f) b,Frame.trace,Frame.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [t.base,e.inverse m n]
  rfl

theorem pull_div (f : Frame X I) (z : X) :
    ∑ i, grad (christ d h.d) s (d (f.l i)) (f.e i) z =
      ∑ i, grad (christ b g.d) r (b (f.l i)) (f.e i) (c.J z) := by
  have w := f.independent (c.moved f) b (grad (christ b g.d) r).flip
  have v := DFunLike.congr_fun w (c.J z)
  simp only [Frame.trace,_root_.sum_apply,ContinuousLinearMap.flip_apply] at v
  simp only [pull_grad e m n t,e.inverse m n]
  exact v.symm

theorem pull_rough (f : Frame X I) (x y : X) :
    rough f h d s x y = rough f g b r (c.J x) (c.J y) := by
  rw [Green.lap_same f (c.moved f) (g:=g)]
  simp only [rough,pull_hess e m n t,e.inverse m n]
  rfl

theorem pull_curvature (f : Frame X I) (x y : X) :
    rmAct f h d s x y = rmAct f g b r (c.J x) (c.J y) := by
  rw [Green.curvature_same f (c.moved f) (g:=g)]
  simp only [rmAct,t.base,e.curvature m n,e.inverse m n]
  rfl

theorem pull_lich (f : Frame X I) (x y : X) :
    lich f h d s x y = lich f g b r (c.J x) (c.J y) := by
  have k (y : X) : c.covector (s.val y) = r.val (c.J y) := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := c.J.surjective z
    rw [c.covector_apply,t.base]
  simp only [lich,pull_rough e m n t,pull_curvature e m n t,e.ricci m n,e.inverse m n,k]

end Ricci5.Spatial
