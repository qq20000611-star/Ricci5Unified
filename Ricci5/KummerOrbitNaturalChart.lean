import Ricci5.KummerOrbitNaturalCone

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


open Radial
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {z : U}
  {m : U → Marking} {x v w : U → C2}

open private cap_branch from Ricci5.KummerMarkedCapForms

theorem FrameSmoothAt.metric_pair (h : FrameSmoothAt m z) (hx : ContDiffAt ℝ ∞ x z)
    (v w : C2) :
    ContDiffAt ℝ ∞ (fun t => (metricFrame (m t).scale.a (m t).scale.S (x t)).pair v w) z := by
  have co : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have re : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have wt := weight_smooth.contDiffAt.comp z hx.fst
  have vl (u : C2) : ContDiffAt ℝ ∞ (fun t => verticalLinear (x t) u) z := by
    have c : ContDiffAt ℝ ∞ (fun t => coefficient (x t)) z :=
      (contDiffAt_const.mul hx.snd).mul (co.contDiffAt.comp z hx.fst)
    exact ((re.contDiffAt.comp z wt).mul (contDiffAt_const (c:=u.2))).add
      (c.mul (contDiffAt_const (c:=u.1)))
  obtain ⟨q,d⟩ := h.cap_profiles hx
  have A := q.div (wt.pow 2) (pow_ne_zero _ (weight_pos _).ne')
  have B := d.div ((contDiffAt_const (c:=(4:ℝ))).mul q)
    (mul_ne_zero (by norm_num) (capQ_pos (m z).scale.ha (m z).scale.hS _).ne')
  exact (((re.contDiffAt.comp z A).mul (contDiffAt_const (c:=star v.1))).mul
    (contDiffAt_const (c:=w.1))).add
      (((re.contDiffAt.comp z B).mul (co.contDiffAt.comp z (vl v))).mul (vl w))

theorem FrameSmoothAt.chart_field (h : FrameSmoothAt m z) (hx : ContDiffAt ℝ ∞ x z)
    (e : ℍ) (i : ChartIndex) (v w : C2) :
    ContDiffAt ℝ ∞ (fun t => (m t).field e i (x t) v w) z := by
  cases i with
  | window t =>
    simp only [Marking.field,reference_value,chartFrame]
    exact contDiffAt_const
  | cap b s =>
    simp only [Marking.field]
    by_cases hz : (x z).2 = 0
    · have sm : ContDiffAt ℝ ∞ (fun t => dOne (referenceOne (m t).scale (.cap b s)
          (star (m t).rotation * e * (m t).rotation)) (x t) ![v,w]) z := by
        simp only [reference_value,chartFrame]
        obtain ⟨a,c,d⟩ := quaternion_parts (h.conjugate e)
        exact ((a.mul (Complex.imCLM.contDiff.contDiffAt.comp z (h.metric_pair hx v w))).add
          (c.mul contDiffAt_const)).add (d.mul contDiffAt_const)
      apply sm.congr_of_eventuallyEq
      have near : ∀ᶠ t in 𝓝 z, radiusSq (x t) < (m t).scale.a^2 :=
        (radiusSq_continuous.continuousAt.comp hx.continuousAt).eventually_lt
          (h.core.pow 2).continuousAt
          (by simpa [Function.comp,radiusSq,hz] using sq_pos_of_pos (m z).scale.ha)
      exact near.mono fun t ht => cap_inner _ _ _ _ _ ht v w
    · have hf : ContDiffAt ℝ ∞ (capLift s (x z).2) (x z) :=
        ((capLift_analytic s hz).restrict_scalars ℝ).of_le le_top
      have dl := (hf.fderiv_right (m:=∞) (by simp)).comp z hx
      have pos : 0 < flatNorm (capLift s (x z).2 (x z)) :=
        (lift_norm s hz hz).symm ▸ radiusSq_pos hz
      have sm := h.marked_cone e (hf.comp z hx) pos
        (dl.clm_apply (contDiffAt_const (c:=v))) (dl.clm_apply (contDiffAt_const (c:=w)))
      apply sm.congr_of_eventuallyEq
      have hc := (localRoot_analytic hz).comp (x z) (contDiffAt_snd (𝕜:=ℂ) (n:=⊤))
      filter_upwards [hx.snd.continuousAt.eventually_ne hz,
        hx.continuousAt.tendsto.eventually (hc.eventually (by decide))] with t ht ht'
      rw [cap_branch _ (m t).unit (m t).band e b s ht hz ht'.continuousAt]
      rfl

end Ricci5.Kummer.Forms.IndependentMarking
