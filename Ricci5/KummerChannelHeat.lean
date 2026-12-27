import Ricci5.KummerChannelSpatial

/-! # Heat-coordinate transition equations in the spatial atlas -/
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

theorem real_pp (d : ContDiffAt ℝ ∞ F (pack p)) (i j : Ix) :
    partialDeriv (partialDeriv (HeatGauge.atTime F p.1) j) i p.2 = ds i (ds j F) (pack p) := by
  have e : ContinuousAt (fun x => pack (p.1,x)) p.2 :=
    pack_smooth.continuous.continuousAt.comp (f:=fun x => (p.1,x)) (by fun_prop)
  have v : ∀ᶠ z in 𝓝 (pack p), DifferentiableAt ℝ F z :=
    ((d.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ a =>
      a.differentiableAt one_ne_zero
  have l : partialDeriv (HeatGauge.atTime F p.1) j =ᶠ[𝓝 p.2] HeatGauge.atTime (ds j F) p.1 :=
    (e.eventually v).mono fun x h => HeatGauge.eu_partial (x:=x) (t:=p.1) h j
  rw [partial_germ_eq l]
  exact HeatGauge.eu_partial ((ds_c (n:=1) (d.of_le (by simp)) j).differentiableAt one_ne_zero) i

theorem real_heat (r : HeatGauge.Classical T α m D) (d : pack p ∈ D)
    (u : ∀ᶠ y in 𝓝 (pack p), Morph T α (plain m) (plain n) φ y) (i : Ix) :
    clock (fun y => coordinates φ y i) p =
      HeatGauge.lap (HeatGauge.field m p.1) (fun x => coordinates φ (p.1,x) i) p.2 := by
  have h := (homogeneous r.domain u.self_of_nhds i).2
  rw [Coeff.principal,HeatGauge.eu_time r.domain d] at h
  change clock (fun y => coordinates φ y i) p =
    HeatGauge.lap (HeatGauge.field m p.1) (HeatGauge.atTime (φ i) p.1) p.2
  rw [HeatGauge.lap,r.inverse d]
  simp only [real_pp (smooth r d u i)]
  exact sub_eq_zero.mp h

theorem transition (r : HeatGauge.Classical T α m D) (k : HeatGauge.Classical T α n R)
    (d : pack p ∈ D) (h : moveTo φ (pack p) ∈ R)
    (u : ∀ᶠ y in 𝓝 (pack p), Morph T α (plain m) (plain n) φ y) :
    Motion.HeatChange (coordinates φ) (HeatGauge.field m) (HeatGauge.field n) p := by
  have c := real_smooth (p:=p) (smooth r d u) le_rfl
  refine ⟨c,⟨r.regular d,k.regular h,(sl_smooth c).of_le (by simp),?_⟩,real_heat r d u⟩
  have e : ContinuousAt (fun x => pack (p.1,x)) p.2 :=
    pack_smooth.continuous.continuousAt.comp (f:=fun x => (p.1,x)) (by fun_prop)
  filter_upwards [e.eventually (eventually_eventually_nhds.mpr u),
    e.eventually (r.domain.openSet.eventually_mem d)] with x l v
  exact covariant (p:=(p.1,x)) l.self_of_nhds fun i => (smooth r v l i).differentiableAt (by simp)

end Ricci5.Channel
