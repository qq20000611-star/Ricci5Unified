import Ricci5.KummerChannelHeat
import Ricci5.KummerGaugeBoundShield

/-! # Conversion of parabolic tests from the Euclidean model to physical coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.Channel

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

open Matrix
variable {a b c : Law} {θ : Ix → Field}

open LocalCoords
variable {m n : Ix → Ix → Field}

open Motion LocalMetric
variable {p : Motion.Z}

theorem physical (d : SpatialAt F (pack p)) (j : Ix) :
    partialDeriv (HeatGauge.atTime F p.1) j p.2 = ds j F (pack p) := by
  change fderiv ℝ (slice F p.1 ∘ HeatGauge.eu) p.2 (Pi.single j 1) = _
  have q : DifferentiableAt ℝ (slice F p.1) (HeatGauge.eu p.2) := d
  rw [(q.hasFDerivAt.comp p.2 HeatGauge.eu.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ (slice F p.1) (HeatGauge.eu p.2)) (HeatGauge.eu_axis j)

theorem physical_second (d : ContDiffAt ℝ 2 (slice F p.1) (HeatGauge.eu p.2)) (i j : Ix) :
    partialDeriv (partialDeriv (HeatGauge.atTime F p.1) j) i p.2 =
      ds i (ds j F) (pack p) := by
  have h : partialDeriv (HeatGauge.atTime F p.1) j =ᶠ[𝓝 p.2]
      HeatGauge.atTime (ds j F) p.1 :=
    (HeatGauge.eu.continuousAt.eventually (d.eventually (by norm_num))).mono
      fun x q => physical (p:=(p.1,x)) (q.differentiableAt (by norm_num)) j
  rw [partial_germ_eq h]
  exact physical (p:=p) (F:=ds j F) (dx_diff d j) i

theorem test (o : Interior T α D) (v : pack p ∈ D) (h : Second T α F (pack p)) :
    GaugeBound.Test (F ∘ pack) p := by
  have d := h.smooth.self_of_nhdsWithin (o.slabSet v)
  have e : slab T ∈ 𝓝 (pack p) := mem_of_superset (o.openSet.mem_nhds v) o.slabSet
  have w : Icc 0 T ∈ 𝓝 p.1 :=
    (show ContinuousAt (fun t => (t,HeatGauge.eu p.2)) p.1 by fun_prop) e
  exact ⟨((h.value.zero.cont o.frac).continuousAt e).comp pack_smooth.continuous.continuousAt,
    d.time.differentiableAt w,d.space.comp p.2 HeatGauge.eu.contDiff.contDiffAt⟩

theorem cost (r : HeatGauge.Classical T α m D) (v : pack p ∈ D)
    (h : Second T α F (pack p)) :
    GaugeBound.cost (HeatGauge.field m) (F ∘ pack) p = (plain m).act T F (pack p) := by
  rw [act_plain,Coeff.principal,HeatGauge.eu_time r.domain v]
  change clock (F ∘ pack) p - HeatGauge.lap (HeatGauge.field m p.1) (HeatGauge.atTime F p.1) p.2 = _
  rw [HeatGauge.lap,r.inverse v]
  simp only [physical_second (p:=p) (F:=F) (h.smooth.self_of_nhdsWithin (r.domain.slabSet v)).space]
  rfl

end Ricci5.Channel
