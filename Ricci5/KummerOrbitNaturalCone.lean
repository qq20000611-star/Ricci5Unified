import Ricci5.KummerOrbitNaturalRadial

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

theorem FrameSmoothAt.twisted (h : FrameSmoothAt m z) (hx : ContDiffAt ℝ ∞ x z) :
    ContDiffAt ℝ ∞ (fun t => Forms.twist (m t).scale.a (star (m t).rotation) (x t)) z := by
  have st : ContDiffAt ℝ ∞ (fun t => star (m t).rotation) z :=
    quatStar.contDiff.contDiffAt.comp z h.rot
  exact quat.symm.contDiff.contDiffAt.comp z
    (turn_smoothAt h.core (m z).scale.ha st (quat.contDiff.contDiffAt.comp z hx)
      ((Quaternion.normSq_star _).trans (m z).unit) (by simpa using (m z).band))

theorem FrameSmoothAt.twisted_deriv (h : FrameSmoothAt m z) (hx : ContDiffAt ℝ ∞ x z) :
    ContDiffAt ℝ ∞ (fun t => fderiv ℝ (Forms.twist (m t).scale.a (star (m t).rotation)) (x t)) z := by
  have hm : FrameSmoothAt (m ∘ Prod.fst : U × C2 → Marking) (z,x z) :=
    FrameSmoothAt.comp (f:=Prod.fst) h contDiffAt_fst
  have joint : ContDiffAt ℝ ∞ (uncurry (fun t =>
      Forms.twist (m t).scale.a (star (m t).rotation))) (z,x z) :=
    hm.twisted contDiffAt_snd
  exact joint.fderiv hx (by simp)

theorem area_joint (hv : ContDiffAt ℝ ∞ v z) (hw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (fun t => area (v t) (w t)) z :=
  (hv.fst.mul hw.snd).sub (hv.snd.mul hw.fst)

theorem FrameSmoothAt.cone_energy (h : FrameSmoothAt m z) (hx : ContDiffAt ℝ ∞ x z)
    (hp : 0 < flatNorm (x z)) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun t => coneEnergy (m t).scale (x t) (v t)) z := by
  have hn : ContDiffAt ℝ ∞ (fun t => flatNorm (x t)) z :=
    (normSq_smooth.contDiffAt.comp z hx.fst).add (normSq_smooth.contDiffAt.comp z hx.snd)
  obtain ⟨q,d⟩ := h.radial hn hp
  have hc : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hr : ContDiffAt ℝ ∞ (fun t => radialLinear (x t) (v t)) z :=
    ((hc.contDiffAt.comp z hx.fst).mul hv.fst).add ((hc.contDiffAt.comp z hx.snd).mul hv.snd)
  exact ((q.div (hn.pow 2) (pow_ne_zero _ hp.ne')).mul
    (normSq_smooth.contDiffAt.comp z (area_joint hx hv))).add
      ((d.div q (momentum_pos _ _ hp).ne').mul (normSq_smooth.contDiffAt.comp z hr))

theorem FrameSmoothAt.marked_cone (h : FrameSmoothAt m z) (e : ℍ)
    (hx : ContDiffAt ℝ ∞ x z) (hp : 0 < flatNorm (x z))
    (hv : ContDiffAt ℝ ∞ v z) (hw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (fun t => markedCone (m t).scale (m t).rotation e (x t) (v t) (w t)) z := by
  have ht := h.twisted hx
  have pos : 0 < flatNorm (Forms.twist (m z).scale.a (star (m z).rotation) (x z)) := by
    rwa [twist_norm _ ((Quaternion.normSq_star _).trans (m z).unit) (by simpa using (m z).band)]
  have dl := h.twisted_deriv hx
  have a := dl.clm_apply hv
  have b := dl.clm_apply hw
  have c := b.const_smul Complex.I
  obtain ⟨i,j,k⟩ := quaternion_parts (h.conjugate e)
  have f := area_joint a b
  exact ((i.mul (((h.cone_energy ht pos (a.sub c)).sub
    (h.cone_energy ht pos (a.add c))).div_const 4)).add
      (j.mul (Complex.reCLM.contDiff.contDiffAt.comp z f))).add
        (k.mul (Complex.imCLM.contDiff.contDiffAt.comp z f))

end Ricci5.Kummer.Forms.IndependentMarking
