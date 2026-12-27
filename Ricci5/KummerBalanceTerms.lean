import Ricci5.KummerBalanceAdjust
import Ricci5.KummerBalanceGauge

/-! # Regularized reference drift and its differential -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {g f : Jet V} {b d : Sharp V}
  (a : Frame V ι) (m : g.Metric b) (x y : V)

namespace Adjust
variable {F : Tri V ℝ} {H : Quad V ℝ} {C : Bi V V} {D : Tri V V} (r : Adjust g F H C D)

def velocity (a : Frame V ι) (d b : Sharp V) (F : Tri V ℝ) :=
  a.trace d (christ b F)

def velocityD (a : Frame V ι) (f : Jet V) (d : Sharp V)
    (g : Jet V) (b : Sharp V) (F : Tri V ℝ) (H : Quad V ℝ) (x : V) :=
  a.trace d (variation g b F H x) + a.trace (derivInv d (f.d x)) (christ b F)

include m r

theorem trace : velocity a d b F = traceConn a d g b + a.trace d C := by
  rw [velocity,r.value m]
  simp only [traceConn,Frame.trace,add_apply,Finset.sum_add_distrib]

theorem traceD : velocityD a f d g b F H x =
    traceRate a f d g b x + a.trace d (D x) + a.trace (derivInv d (f.d x)) C := by
  rw [velocityD,r.value m,r.derivative m]
  simp only [traceRate,Frame.trace,add_apply,Finset.sum_add_distrib]
  abel

end Adjust

end Ricci5.Balance
