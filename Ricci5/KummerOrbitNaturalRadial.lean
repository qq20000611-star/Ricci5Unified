import Ricci5.KummerOrbitNaturalFrame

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

structure FrameSmoothAt (m : U → Marking) (z : U) : Prop where
  rot : ContDiffAt ℝ ∞ (fun t => (m t).rotation) z
  core : ContDiffAt ℝ ∞ (fun t => (m t).scale.a) z
  shell : ContDiffAt ℝ ∞ (fun t => (m t).scale.S) z

theorem FrameSmoothAt.comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → U} {y : V} (h : FrameSmoothAt m (f y)) (hf : ContDiffAt ℝ ∞ f y) :
    FrameSmoothAt (m ∘ f) y :=
  ⟨h.rot.comp y hf,h.core.comp y hf,h.shell.comp y hf⟩

def quatStar : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun r q => Quaternion.star_smul r q }

theorem FrameSmoothAt.conjugate (h : FrameSmoothAt m z) (e : ℍ) :
    ContDiffAt ℝ ∞ (fun t => star (m t).rotation * e * (m t).rotation) z :=
  ((quatStar.contDiff.contDiffAt.comp z h.rot).mul contDiffAt_const).mul h.rot

theorem quaternion_parts {q : U → ℍ} (hq : ContDiffAt ℝ ∞ q z) :
    ContDiffAt ℝ ∞ (fun t => (q t).imI) z ∧ ContDiffAt ℝ ∞ (fun t => (q t).imJ) z ∧
    ContDiffAt ℝ ∞ (fun t => (q t).imK) z := by
  have h := quat.symm.contDiff.contDiffAt.comp z hq
  exact ⟨Complex.imCLM.contDiff.contDiffAt.comp z h.fst,
    Complex.reCLM.contDiff.contDiffAt.comp z h.snd,Complex.imCLM.contDiff.contDiffAt.comp z h.snd⟩

theorem FrameSmoothAt.radial (h : FrameSmoothAt m z) {r : U → ℝ}
    (hr : ContDiffAt ℝ ∞ r z) (hp : 0 < r z) :
    ContDiffAt ℝ ∞ (fun t => momentum (m t).scale.a (m t).scale.S (r t)) z ∧
    ContDiffAt ℝ ∞ (fun t => Radial.density (m t).scale.a (m t).scale.S (r t)) z := by
  have hs := (m z).scale.hS
  have arg := hr.div h.shell hs.ne'
  have hd : ContDiff ℝ ∞ (deriv cutoff) := ContDiff.deriv' (by simpa using cutoff_smooth)
  constructor
  · apply ContDiffAt.sqrt
    · exact (hr.pow 2).add ((h.core.pow 4).mul (cutoff_smooth.contDiffAt.comp z arg))
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp)
        (mul_nonneg (by positivity) (cutoff_nonneg _))).ne'
  · exact contDiffAt_const.add (((h.core.pow 4).div ((contDiffAt_const.mul h.shell).mul hr)
      (by change 2 * (m z).scale.S * r z ≠ 0; positivity)).mul (hd.contDiffAt.comp z arg))

theorem FrameSmoothAt.cap_profiles (h : FrameSmoothAt m z) (hx : ContDiffAt ℝ ∞ x z) :
    ContDiffAt ℝ ∞ (fun t => capQ (m t).scale.a (m t).scale.S (x t)) z ∧
    ContDiffAt ℝ ∞ (fun t => capD (m t).scale.a (m t).scale.S (x t)) z := by
  by_cases hz : (x z).2 = 0
  · have near : ∀ᶠ t in 𝓝 z, radiusSq (x t) < (m t).scale.S :=
      (radiusSq_continuous.continuousAt.comp hx.continuousAt).eventually_lt h.shell.continuousAt
        (by simpa [Function.comp,radiusSq,hz] using (m z).scale.hS)
    have a : ContDiffAt ℝ ∞ (fun t => Real.sqrt
        (Complex.normSq (x t).2 * CapMetric.weight (x t).1 ^ 2 + (m t).scale.a ^ 4)) z := by
      apply ContDiffAt.sqrt
      · exact ((normSq_smooth.contDiffAt.comp z hx.snd).mul
          ((weight_smooth.contDiffAt.comp z hx.fst).pow 2)).add (h.core.pow 4)
      · simp [hz,(m z).scale.ha.ne']
    constructor
    · apply a.congr_of_eventuallyEq
      filter_upwards [near] with t ht
      rw [capQ,(inner_model _ (m t).scale.hS ht).1,radiusSq_square]
    · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
      exact near.mono fun t ht => (inner_model _ (m t).scale.hS ht).2
  · exact h.radial ((radiusSq_smoothAt hz).comp z hx) (radiusSq_pos hz)

end Ricci5.Kummer.Forms.IndependentMarking
