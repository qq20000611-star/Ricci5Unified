import Ricci5.KummerTransverseRaw
import Ricci5.KummerCylinderSweep

/-! # Varying three-mode integrands in a nonsingular angular chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.MomentFlow

open MeasureTheory Metric
open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame Transverse
open ALE (rad Spin)
open EguchiHanson.AngularForms
open Kummer.PeriodFrame (magnitude)
abbrev Sections := Bool → C2 → Form C2

variable {I : Type*} {l : Filter I} {p : Ultrafilter I} {b : ℝ} {β : I → ℝ}
    {H : I → Sections} {A : Sections} {d : Bool} {x : Space4} {X : I → Space4}

def Varies (l : Filter I) (H : I → Sections) (A : Sections) :=
  ∀ d : Bool, ∀ y : C2, Tendsto (fun w : I × C2 => H w.1 d w.2)
    (l ×ˢ 𝓝 y) (𝓝 (A d y))

def sample (J : Kernel) (d : Bool) (b : ℝ) (A : Sections) (x : Space4) :=
  ∑ i, ∑ j, J.eval i j (x 0,b) * BoltFrame.inspect (tensor A) d (rad b (x 0)) x i j

variable [FlatShape]
theorem test {D : I → Form C2} (m : 0 < b) (a : den d x ≠ 0)
    (h : Tendsto β l (𝓝 b)) (g : Tendsto X l (𝓝 x))
    (k : Tendsto D l (𝓝 (A d (point d x)))) (J : Kernel) :
    Tendsto (fun i => ∑ j, ∑ n, J.eval j n (X i 0,β i) *
      D i (vector d (rad (β i) (X i 0)) (X i) (Spatial.unit j))
        (vector d (rad (β i) (X i 0)) (X i) (Spatial.unit n))) l
      (𝓝 (sample J d b A x)) := by
  refine tendsto_finsetSum _ (fun j _ => tendsto_finsetSum _ fun n _ => ?_)
  have r : Continuous (fun w : Form C2 × C2 × C2 => w.1 w.2.1 w.2.2) :=
    (continuous_fst.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
  have c := g.prodMk_nhds h
  have y := (continuous_apply 0).continuousAt.tendsto.comp g
  exact ((J.smooth j n (x 0,b) m).continuousAt.tendsto.comp (y.prodMk_nhds h)).mul
    (r.continuousAt.tendsto.comp (k.prodMk_nhds
      (((moving m a j).continuousAt.tendsto.comp c).prodMk_nhds
        ((moving m a n).continuousAt.tendsto.comp c))))

theorem Varies.sample_limit (k : Varies l H A) (m : 0 < b) (a : den d x ≠ 0)
    (h : Tendsto β l (𝓝 b)) (g : Tendsto X l (𝓝 x)) (J : Kernel) :
    Tendsto (fun i => sample J d (β i) (H i) (X i)) l (𝓝 (sample J d b A x)) := by
  have w := (smooth_point a).continuousAt.tendsto.comp g
  exact test (D:=fun i => H i d (point d (X i))) m a h g
    ((k d _).comp (tendsto_id.prodMk w)) J

end Ricci5.MomentFlow
