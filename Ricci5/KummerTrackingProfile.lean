import Ricci5.KummerTrackingOperator

/-! # Passing from limits of spatial metric profiles to elliptic operator limits -/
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

open ProductAtlas
open Horizon (State pair)

variable {m : V → E → Fibre} {b : E → Fibre} {P : I → Y → State} {Q : Y → State}

theorem pair_metric (h : ContDiffAt ℝ ∞ b z.2) (e : (ProductAtlas.sq (b z.2)).PosDef) :
    (pair b z.2).1.Metric (pair b z.2).2 := by
  let U : J → Field := fun j y => b y.2 j
  have d : ∀ j, Smooth 1 (U j) z :=
    fun j => ⟨(contDiffAt_pi.mp h j).of_le (by norm_num),by change DifferentiableWithinAt ℝ (fun _ : ℝ => b z.2 j) (Icc 0 1) z.1; fun_prop⟩
  rw [show pair b z.2 = _ from Horizon.read_pair (U:=U) (x:=z.2) (t:=z.1)
    EventuallyEq.rfl e]
  exact layer_metric d e

theorem elliptic (h : ContDiffAt ℝ ∞ b z.2) (e : (ProductAtlas.sq (b z.2)).PosDef)
    (d : Q z = pair b z.2) : pos (law Q) z := by
  apply ProductAtlas.elliptic (G:=fun y => (Q y).1) (B:=fun y => (Q y).2)
  rw [d]
  exact pair_metric (z:=z) h e

theorem profile (k : Fraction α) (a : Track l T α F z v)
    (h : ContDiffAt ℝ ∞ (Function.uncurry m) (v,z.2))
    (e : (ProductAtlas.sq (m v z.2)).PosDef)
    (d : ∀ᶠ y in joint l T z, P y.1 y.2 = pair (m (F y.1 y.2)) y.2.2) :
    Track l T α P z (pair (m v) z.2) := by
  let f : V × E → State := fun q => pair (m q.1) q.2
  have c : ContDiffAt ℝ 1 f (v,z.2) :=
    (Horizon.pair_smooth (g:=m) (c:=v) (x:=z.2) h e).of_le (by norm_num)
  have r := (a.prod (space l T z k)).comp (u:=f) c
  change Track l T α P z (f (v,z.2))
  apply r.congr _ rfl
  filter_upwards [d] with y u
  exact u.symm

end Ricci5.Tracking
