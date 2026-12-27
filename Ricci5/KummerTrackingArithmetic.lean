import Ricci5.KummerAveragingMean

/-! # Scalar arithmetic for converging Hölder families -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Tracking

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T S α r s : ℝ} {z y : Y} {f g : I → Field}
variable {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F F' : I → Y → V} {G : I → Y → W} {v v' : V} {w : W} {u : V → W}

theorem fixed (a : ℝ) : Track l T α (fun _ _ => a) z a :=
  const tendsto_const_nhds _ _ _

namespace Track

theorem mul (a : Track l T α f z r) (b : Track l T α g z s) :
    Track l T α (fun n y => f n y * g n y) z (r*s) :=
  (a.prod b).comp (u:=fun x : ℝ × ℝ => x.1*x.2) (by fun_prop)

theorem add (a : Track l T α f z r) (b : Track l T α g z s) :
    Track l T α (fun n y => f n y + g n y) z (r+s) :=
  (a.prod b).comp (u:=fun x : ℝ × ℝ => x.1+x.2) (by fun_prop)

theorem sub (a : Track l T α f z r) (b : Track l T α g z s) :
    Track l T α (fun n y => f n y - g n y) z (r-s) :=
  (a.prod b).comp (u:=fun x : ℝ × ℝ => x.1-x.2) (by fun_prop)

theorem div (a : Track l T α f z r) (b : Track l T α g z s) (p : s ≠ 0) :
    Track l T α (fun n y => f n y / g n y) z (r/s) :=
  (a.prod b).comp (u:=fun x : ℝ × ℝ => x.1/x.2) (contDiffAt_fst.div contDiffAt_snd p)

theorem pow (a : Track l T α f z r) (n : ℕ) :
    Track l T α (fun m y => f m y ^ n) z (r^n) :=
  a.comp (u:=fun x : ℝ => x^n) (by fun_prop)

theorem sqrt (a : Track l T α f z r) (p : r ≠ 0) :
    Track l T α (fun n y => Real.sqrt (f n y)) z (Real.sqrt r) :=
  a.comp (u:=Real.sqrt) (contDiffAt_id.sqrt p)

theorem inv (a : Track l T α f z r) (p : r ≠ 0) :
    Track l T α (fun n y => (f n y)⁻¹) z r⁻¹ :=
  a.comp (u:=fun x : ℝ => x⁻¹) (contDiffAt_id.inv p)

theorem smul (a : Track l T α f z r) (h : Track l T α F z v) :
    Track l T α (fun n y => f n y • F n y) z (r • v) :=
  (a.prod h).comp (u:=fun x : ℝ × V => x.1 • x.2) (by fun_prop)

end Track

end Ricci5.Tracking
