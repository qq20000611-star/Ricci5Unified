import Ricci5.KummerBoltScalarBarrier
import Ricci5.KummerCovariantScalarSlopes

/-! # A two-chart maximum principle using the intrinsic product Laplacian -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltHeat

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open BoltFrame (encode)
open BoltScalar (roof)
open Spatial (standard)
variable {p : C2} {i : Bool} {V : ALE.Spin} {f : Quantity} {w : Space Space4}
  {s T t l u L η D δ z₀ z : ℝ}

def view (f : Quantity) (t : ℝ) (i : Bool) (w : Space Space4) :=
  f t w.1 i (encode.symm w.2)

def penalty (η δ z₀ : ℝ) (F : Space Space4 → ℝ) :=
  (F + η • (roof ∘ v)) + (-δ) • (fun w => (w.1-z₀)^2)

variable [FlatShape]
def diffusion (V : ALE.Spin) := CovariantScalar.lap (standard 4).axial
  (Relabel.cylinder (BoltFrame.metric V)) (CovariantScalar.lift (BoltFrame.sharp V))

structure Subheat (V : ALE.Spin) (T : ℝ) (f : Quantity) : Prop where
  band : Mark.Band V
  unit : PeriodFrame.magnitude V = (1:ℝ)^2
  continuous : ∀ i, ContinuousOn (fun q : HeatPoint => f q.1 q.2.1 i q.2.2) (pastSet T)
  glue : ∀ t≤T, ∀ z, Compatible (f t z)
  time : ∀ t≤T, ∀ z i p, DifferentiableAt ℝ (fun r => f r z i p) t
  smooth : ∀ t≤T, ∀ i, ContDiff ℝ 2 (view f t i)
  pde : ∀ t≤T, ∀ z i p, deriv (fun r => f r z i p) t ≤ diffusion V (view f t i) (z,encode p)

end Ricci5.BoltHeat
