import Ricci5.CapStrongConvergence
import Ricci5.EguchiHansonChartVolume

/-! The r^(-2-σ) estimate in the physical metric gives a common
square-integrable majorant on the compactified chart. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

def envelope (a σ C : ℝ) (x : OpenChart) := C*(radial a x.val.1)^(-(σ+2))

theorem envelope_integrable (ha : 0<a) {σ C : ℝ} (hσ : 0<σ) (hC : 0≤C) :
    MemLp (envelope a σ C) 2 (chartVol ha) := by
  have m : Measurable (envelope a σ C) := by
    unfold envelope radial
    fun_prop
  unfold chartVol
  rw [memLp_map_measure_iff m.aestronglyMeasurable (toOpen_meas ha).aemeasurable]
  have hm : AEStronglyMeasurable (envelope a σ C ∘ toOpen ha) (endMeasure a) :=
    (m.comp (toOpen_meas ha)).aestronglyMeasurable
  have b : ∀ᵐ y ∂metricEndVolume a a, ‖(envelope a σ C ∘ toOpen ha) y‖≤C*y.1^(-(σ+2)) := by
    filter_upwards [ae_box ha] with y h
    rw [Function.comp_apply,envelope,toOpen_eq ha h,pull,radial_shrink ha h.1,Real.norm_eq_abs]
    have p := ha.trans h.1
    exact (abs_of_nonneg (by positivity)).le
  rw [endVolume_eq ha le_rfl] at b ⊢
  exact (heat_derivative_L2 ha hσ hm b).1

structure PowerField (a T : ℝ) where
  val : Profile OpenChart Columns
  σ : ℝ
  C : ℝ
  exponent : 0<σ
  constant : 0≤C
  continuous : ∀ t≤T, ∀ z, Continuous (val t z)
  decay : ∀ t≤T, ∀ z x, ‖val t z x‖≤envelope a σ C x

namespace PowerField

theorem major (w : PowerField a T) (ha : 0<a) :
    MemLp (envelope a w.σ w.C) 2 (chartVol ha) :=
  envelope_integrable ha w.exponent w.constant

theorem square (w : PowerField a T) (ha : 0<a) (ht : t≤T) (z) :
    MemLp (w.val t z) 2 (chartVol ha) :=
  (w.major ha).of_le (w.continuous t ht z).aestronglyMeasurable
    (ae_of_all _ fun x => (w.decay t ht z x).trans (le_abs_self _))

def asLp (w : PowerField a T) (ha : 0<a) (t z : ℝ) : Fibre ha :=
  if h : t≤T then (w.square ha h z).toLp _ else 0

theorem rep (w : PowerField a T) (ha : 0<a) (ht : t≤T) (z) :
    w.val t z=ᵐ[chartVol ha] w.asLp ha t z := by
  rw [asLp,dif_pos ht]
  exact (w.square ha ht z).coeFn_toLp.symm

def bound (w : PowerField a T) (ha : 0<a) :=
  ∫ x, ‖envelope a w.σ w.C x‖^2 ∂chartVol ha

theorem norm_bound (w : PowerField a T) (ha : 0<a) (ht : t≤T) (z : ℝ) :
    ‖w.asLp ha t z‖^2≤w.bound ha := by
  rw [norm_sq_of_rep (w.rep ha ht z)]
  have p := w.square ha ht z
  have q := w.major ha
  apply integral_mono ((memLp_two_iff_integrable_sq_norm p.aestronglyMeasurable).mp p)
    ((memLp_two_iff_integrable_sq_norm q.aestronglyMeasurable).mp q)
  exact fun x => pow_le_pow_left₀ (norm_nonneg _) ((w.decay t ht z x).trans (le_abs_self _)) _

end PowerField

end Ricci5.EguchiHanson.Link
