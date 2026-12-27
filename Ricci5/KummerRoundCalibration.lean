import Ricci5.KummerRoundCone

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Sharp two-form calibration on the exact part of a punctured cap. -/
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


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

theorem cone_calibration (P : BackgroundScale) (e : ℍ) {x : C2} {r : ℝ}
    (hx : 0 < flatNorm x) (hr : 0 < r) (hQ : Radial.momentum P.a P.S (flatNorm x) = r^2)
    (hD : Radial.density P.a P.S (flatNorm x) = 1) (v w : C2) :
    (cone P e x v w)^2 ≤ Quaternion.normSq e * (coneEnergy P x v * coneEnergy P x w) := by
  let L := coneFrame x r
  have hL (u : C2) : flatNorm (L u) = coneEnergy P x u := by
    unfold coneEnergy
    rw [hQ,hD]
    exact coneFrame_square _
  have sub : L (v-Complex.I • w) = L v - Complex.I • L w := by
    ext1 <;> simp [L,coneFrame,area,radialLinear,Complex.real_smul] <;> ring
  have add : L (v+Complex.I • w) = L v + Complex.I • L w := by
    ext1 <;> simp [L,coneFrame,area,radialLinear,Complex.real_smul] <;> ring
  have pol := congrArg Complex.im (euclideanFrame.polarization (L v) (L w))
  have sqr (u : C2) : euclideanFrame.square u = flatNorm u := by
    simp [euclideanFrame,HermitianCoframe.square,flatNorm]
  simp only [sqr,← sub,← add,hL,Complex.mul_im] at pol
  have ip : (euclideanFrame.pair (L v) (L w)).im =
      (coneEnergy P x (v-Complex.I • w)-coneEnergy P x (v+Complex.I • w))/4 := by
    simp at pol
    linarith only [pol]
  let q := imaginary e.imI (-e.imJ) (-e.imK)
  have hn : Quaternion.normSq q ≤ Quaternion.normSq e := by
    simp only [Quaternion.normSq_def',q,imaginary]
    nlinarith only [sq_nonneg e.re]
  have eq : cone P e x v w = euclidean q (L v) (L w) := by
    rw [euclidean,ip,show area (L v) (L w) = -area v w from coneFrame_area hx hr _ _]
    simp [q,imaginary,cone]
  rw [eq,←hL,←hL]
  exact (flat_calibration q _ _).trans (mul_le_mul_of_nonneg_right hn
    (mul_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))))

end Ricci5.Kummer.Forms.IndependentMarking
