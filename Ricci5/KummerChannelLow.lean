import Ricci5.KummerChannelPotential
import Ricci5.KummerIntrinsicBounds

/-! # A heat chart is a spatial isometry of class C² on its raw patch -/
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

variable {e : Engine T α a D}

theorem Morph.covariant (v : Morph T α a b φ (pack p)) :
    HeatGauge.field a.m p.1 p.2 = Motion.pull (coordinates φ) (HeatGauge.field b.m) p.1 p.2 := by
  change (base a (pack p))⁻¹ =
    (Motion.J (coordinates φ) p)ᵀ * (base b (moveTo φ (pack p)))⁻¹ *
      Motion.J (coordinates φ) p
  let K := diff φ (pack p)
  have w := (Matrix.isUnit_iff_isUnit_det K).mp v.frame
  have u : Motion.J (coordinates φ) p = diff φ (pack p) :=
    Matrix.ext fun i j => physical (p:=p) (F:=φ i) (v.space i) j
  rw [v.push,u,Matrix.mul_inv_rev,Matrix.mul_inv_rev,←Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (K.isUnit_det_transpose w),one_mul,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ w,mul_one]

theorem Engine.pos (k : pack p ∈ e.S) : (HeatGauge.field a.m p.1 p.2).PosDef := by
  have u := e.front k
  have h : Motion.J (coordinates e.φ) p = diff e.φ (pack p) :=
    Matrix.ext fun i j => physical (p:=p) (F:=e.φ i) (u.space i) j
  have j : Function.Injective (Motion.J (coordinates e.φ) p).mulVec :=
    Matrix.mulVec_injective_of_isUnit (h.symm ▸ u.frame)
  have d : (HeatGauge.field e.n p.1 (coordinates e.φ p)).PosDef :=
    (e.classical.regular (x:=coordinates e.φ p) (t:=p.1) (e.sheet.forward k)).at_point
  rw [u.covariant,Motion.pull]
  have g : (Motion.J (coordinates e.φ) p)ᴴ = (Motion.J (coordinates e.φ) p)ᵀ :=
    Matrix.ext fun i j => by simp
  rw [← g]
  exact d.conjTranspose_mul_mul_same j

theorem Engine.low (k : pack p ∈ e.S) :
    Intrinsic.Low (HeatGauge.field a.m p.1) (HeatGauge.field e.n p.1)
      (sl (coordinates e.φ) p.1) p.2 := by
  have c : ContinuousAt (fun x => pack (p.1,x)) p.2 :=
    pack_smooth.continuous.continuousAt.comp (f:=fun x => (p.1,x)) (by fun_prop)
  have h := c.eventually (e.sheet.source.openSet.eventually_mem k)
  constructor
  · exact h.mono fun x j => e.pos (p:=(p.1,x)) j
  · exact e.classical.regular (x:=coordinates e.φ p) (t:=p.1) (e.sheet.forward k)
  · apply contDiffAt_pi.mpr
    intro i
    exact (test (p:=p) (F:=e.φ i) e.sheet.source k (e.sheet.smooth i _ k)).space
  · change HeatGauge.field a.m p.1 =ᶠ[𝓝 p.2] Motion.pull (coordinates e.φ)
      (HeatGauge.field e.n) p.1
    filter_upwards [h] with x j
    have b : (plain e.n).m = e.n := rfl
    have l := Morph.covariant (p:=(p.1,x)) (e.front j)
    rw [b] at l
    exact l

end Ricci5.Channel
