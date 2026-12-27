import Ricci5.EguchiHansonPhysicalTests

/-! Weighted rescaled fields and physical zero moments give the limiting
kernel orthogonality. The amplitude need not stay bounded. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments

variable {h1 : (0:ℝ)<1} {p : PhysicalTests h1} {w : OpenChart → Columns}

structure PhysicalLimit (p : PhysicalTests h1) (w : OpenChart → Columns) where
  U : ℕ → OpenChart → Columns
  A : ℕ → ℝ
  W : ℝ
  σ : ℝ
  exponent : 0<σ
  constant : 0≤W
  measurable : ∀ n, AEStronglyMeasurable (U n) (chartVol h1)
  weight : ∀ n, ∀ᵐ x ∂chartVol h1, ‖A n • U n x‖ ≤
    W*(distanceR (p.b n) x/p.b n)^(-σ)
  limit : ∀ᵐ x ∂chartVol h1, Tendsto (fun n => A n • U n x) atTop (𝓝 (w x))
  moment : ∀ n i, physicalMoment (p.radius n) (p.R n) (p.J n) (p.Z n i) (U n)=0

namespace PhysicalLimit

def radial (h : PhysicalLimit p w) (i : Fin 3) : RadialMoments h1 (modeField 1 i) w where
  tests n := p.test n i
  fields n x := h.A n • h.U n x
  σ := h.σ
  Q := p.D*p.Q
  W := h.W
  exponent := h.exponent
  test_nn := mul_nonneg p.density_const p.mode_const
  field_nn := h.constant
  measurable n := (p.measurable n i).inner ((h.measurable n).const_smul (h.A n))
  test n := p.test_bound n i
  field n := by
    filter_upwards [h.weight n] with x b
    rw [distance_scale,mul_div_cancel_left₀ _ (p.radius n).ne'] at b
    exact b
  test_lim := p.test_limit i
  field_lim := h.limit
  moment n := by
    have e := scaled_pairing (p.radius n) h1 (p.R n) (h.A n) (p.J n) (p.Z n i) (h.U n)
    rw [h.moment n i,mul_zero] at e
    exact e

def material (h : PhysicalLimit p w) (i : Fin 3) :
    MaterialLimit (chartVol h1) (modeField 1 i) w := (h.radial i).material

theorem orthogonal (h : PhysicalLimit p w) (i : Fin 3) :
    Integrable (fun x => ⟪modeField 1 i x,w x⟫) (chartVol h1) ∧
      (∫ x, ⟪modeField 1 i x,w x⟫ ∂chartVol h1)=0 :=
  ⟨(h.material i).integrable,(h.material i).zero⟩

end PhysicalLimit

end Ricci5.EguchiHanson.Link
