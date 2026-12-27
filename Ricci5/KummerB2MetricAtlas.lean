import Ricci5.KummerB2TransportSection
import Ricci5.KummerB2Site
import Ricci5.KummerB2Invert
import Ricci5.KummerPatchHomothety
import Ricci5.KummerPhysicalHomogeneity

/-! # Constructing the rough operator in fixed-marking physical charts -/
noncomputable section
open Filter Topology Set Matrix
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open RealGeometry
open Schauder.SecondOrder.Change
open Concentration.Physical (rough_smul)
open Metric (ball)
local notation "∞" => (⊤ : ℕ∞)
variable [FlatShape] {Ω ι : Type*}

/-- The same reference metric is used to name sections over all
charts. No Laplacian, solution or estimate is part of these data. -/
structure MetricAtlas (Ω ι : Type*) (ref : Metric) where
  R : ℝ
  pos : 0 < R
  s : Ω → ι → ℝ
  radius : ∀ w i, 0 < s w i
  read : Ω → ι → Section ref →ₗ[ℝ] (X → X)
  P : Ω → Metric
  G : Ω → ι → X → Mx
  metric : ChartMetric R (fun t : Ω × ι => G t.1 t.2)
  smooth : ∀ w i v j x, x ∈ ball (0:X) R →
    ContDiffAt ℝ ∞ (fun y => read w i v y j) x
  chart : Ω → ι → OpenPartialHomeomorph X Resolved
  center : ∀ w, Function.Surjective (fun i => chart w i 0)
  source : ∀ w i, ball (0:X) R ⊆ (chart w i).source
  site : ∀ w i x, x ∈ ball (0:X) R → ∃ Y, ∀ᶠ y in 𝓝 x,
    SiteFrame (P w) (fun z => (s w i)^2 • G w i z)
      (fun T => s w i • read w i (reindex (P w) ref T)) (chart w i) Y y

namespace MetricAtlas
variable {ref : Metric} (a : MetricAtlas Ω ι ref)

def op (w : Ω) : Section ref →ₗ[ℝ] Section ref :=
  (reindex (a.P w) ref).toLinearMap.comp
    ((roughLinear (a.P w)).comp (reindex ref (a.P w)).toLinearMap)

theorem rough (w i v x) (hx : x ∈ ball (0:X) a.R) :
    roughOne (a.G w i) (a.read w i v) x =
      (a.s w i)^2 • a.read w i (a.op w v) x := by
  obtain ⟨Y,t⟩ := a.site w i x hx
  have h := SiteFrame.equation t (reindex ref (a.P w) v)
  have s := a.radius w i
  rw [rough_smul_metric _ _ _ (sq_pos_of_pos s),rough_smul] at h
  change ((a.s w i)^2)⁻¹ • a.s w i • roughOne (a.G w i) (a.read w i v) x =
    a.s w i • a.read w i (a.op w v) x at h
  rw [smul_comm,smul_right_inj s.ne'] at h
  exact (inv_smul_eq_iff₀ (sq_pos_of_pos s).ne').mp h

def atlas : Atlas Ω ι (Section ref) where
  R := a.R
  pos := a.pos
  s := a.s
  radius := a.radius
  read := a.read
  G := a.G
  metric := a.metric
  smooth := a.smooth
  op := a.op
  rough := a.rough

def realization : Realization a.atlas where
  metric := a.P
  bundle w := reindex ref (a.P w)
  laplace _ _ := rfl

end MetricAtlas

end Ricci5.Kummer.AxialGauge.Intrinsic

