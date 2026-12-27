import Ricci5.KummerB2DifferentiateIntegral
import Ricci5.KummerB2Decay

/-! # Marked fibre volumes and dyadic annuli

In each selected frame the physical measure is the scaled density times
a fixed measure. The scalar `s⁴` of the selected frame is absorbed into
that measure. Bounds on annuli are given for the physical volume. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m} {u v : Ω → Param m → V}
variable {a : Ω → ℝ}

open MeasureTheory
open Projection (annulus)
variable {Y : Type*} [MeasurableSpace Y] [Nonempty Y]

def jac (M : Marking A Ω m) (site : Ω → Y → ι) : Quantity Ω m Y :=
  fun w p y => M.density w p (site w y)

structure Volumes (M : Marking A Ω m) (U : Region Ω m) (r : Radii a M.s)
    (Y : Type*) [MeasurableSpace Y] where
  site : Ω → Y → ι
  μ : Ω → Measure Y
  finite : ∀ w, IsFiniteMeasure (μ w)
  data : Measured U μ (M.jac site)
  lower : ℝ
  upper : ℝ
  shell : ℝ
  low : 0 < lower
  up : 0 < upper
  nn : 0 ≤ shell
  mass : ∀ w p, p ∈ U.dom w → total μ (M.jac site) w p ∈ Icc lower upper
  measurable : ∀ w (j : ℕ), MeasurableSet (annulus (M.s w ∘ site w) (r.c*a w*2^j))
  volume : ∀ w p, p ∈ U.dom w → ∀ j : ℕ, r.c*a w*2^j ≤ r.upper →
    (∫ y in annulus (M.s w ∘ site w) (r.c*a w*2^j), M.jac site w p y ∂μ w)
      ≤ shell*(r.c*a w*2^j)^4

namespace Volumes
variable {r : Radii a M.s} (B : M.Volumes U r Y)

def vol := total B.μ (M.jac B.site)
def Vq (B : M.Volumes U r Y) : Quantity Ω m ι := fun w p _ => B.vol w p

omit [Nonempty Y] in
theorem pos (w p) (hp : p ∈ U.dom w) : 0 < B.vol w p :=
  B.low.trans_le (B.mass w p hp).1

omit [Nonempty Y] in
theorem lowerV : Lower U B.Vq := ⟨B.lower,B.low,fun w p hp _ => (B.mass w p hp).1⟩

omit [Nonempty Y] in
theorem jac_full (h : M.SmoothMetric U) : Full U (M.jac B.site) := h.density.reindex _

omit [Nonempty Y] in
theorem measure_le (h : M.SmoothMetric U)
    {L : ℝ} (k : ∀ w p, p ∈ U.dom w → ∀ i, L ≤ M.density w p i)
    (w p) (hp : p ∈ U.dom w) (E : Set Y) :
    L * (B.μ w).real E ≤ ∫ y in E, M.jac B.site w p y ∂B.μ w := by
  let _ := B.finite
  have le := integral_mono (μ:=(B.μ w).restrict E) (integrable_const L)
    (B.data.integrable (B.jac_full h) w p hp).integrableOn
    (show (fun _ => L) ≤ M.jac B.site w p from fun y => k w p hp _)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at le
  exact le

omit [Nonempty Y] in
theorem full (h : M.SmoothMetric U) : Full U B.Vq := by
  let _ := B.finite
  obtain ⟨c,p,k⟩ := h.lower_density
  have d := B.up
  apply B.data.full_total (B.jac_full h) (C:=B.upper/c) (by positivity)
  intro w q hq
  rw [le_div_iff₀' p]
  have e := B.measure_le h k w q hq univ
  rw [Measure.restrict_univ] at e
  exact e.trans (B.mass w q hq).2

theorem annuli (h : M.SmoothMetric U) :
    ∃ C ≥ 0, ∀ w p, p ∈ U.dom w →
      Annuli (B.μ w) (M.s w ∘ B.site w) (r.c*a w) r.upper C := by
  obtain ⟨c,d,k⟩ := h.lower_density
  refine ⟨B.shell/c,div_nonneg B.nn d.le,?_⟩
  intro w p hp
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨mul_pos r.cpos (r.pos w),(r.range w (B.site w y)).1.trans
    (r.range w (B.site w y)).2,div_nonneg B.nn d.le,fun y => r.range w _,B.measurable w,?_⟩
  intro j hj
  rw [div_mul_eq_mul_div,le_div_iff₀' d]
  exact (B.measure_le h k w p hp _).trans (B.volume w p hp j hj)

end Volumes
end Marking
end Ricci5.Kummer.AxialGauge
