import Ricci5.KummerTestSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Continuous inclusion between source spaces. The comparison uses
the separation relative to the test radius and therefore has the
same constant on all charts and all backgrounds. -/
noncomputable section
open Set Function Metric
namespace Ricci5.Kummer
open FibreWeight Concentration Concentration.Physical Schauder

variable {P : BackgroundScale} {ν α β γ F : ℝ} {u : OneForm}

theorem Concentration.Physical.SourceCharts.lower (h : SourceCharts P ν β u F)
    (hf : 0 ≤ F) (ha : 0 < α) (hab : α < β) : SourceCharts P ν α u (2*F) := by
  have inc : F ≤ 2*F := by linarith
  intro c r hr h1 ok j
  obtain ⟨vals,osc⟩ := h c r hr h1 ok j
  let w := rowWeight (-(ν+1)) r c
  have hw : 0 < w := rowWeight_pos _ hr _
  have up := div_le_div_of_nonneg_right inc hw.le
  refine ⟨fun x hx => (vals x hx).trans up,?_⟩
  intro x hx y hy
  have scale (A a : ℝ) : A / (w * r^a) * ‖x-y‖^a = A / w * (‖x-y‖ / r)^a := by
    rw [Real.div_rpow (norm_nonneg _) hr.le]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [scale]
  have nn := div_nonneg (norm_nonneg (x-y)) hr.le
  rcases le_total (‖x-y‖ / r) 1 with near | far
  · apply (osc x hx y hy).trans
    rw [scale]
    exact mul_le_mul up (Real.rpow_le_rpow_of_exponent_ge' nn near ha.le hab.le)
      (Real.rpow_nonneg nn _) (div_nonneg (mul_nonneg (by norm_num) hf) hw.le)
  · apply (abs_sub _ _).trans
    have add := add_le_add (vals x hx) (vals y hy)
    rw [← add_div,← two_mul] at add
    exact add.trans (le_mul_of_one_le_right (div_nonneg (mul_nonneg (by norm_num) hf) hw.le)
      (Real.one_le_rpow far ha.le))

namespace RealGeometry

theorem TestBound.lower (h : TestBound P ν β F u) (ha : 0 < α) (hab : α < β) :
    TestBound P ν α (2*F) u :=
  ⟨mul_nonneg (by norm_num) h.nonneg,fun y => (h.weight y).trans (by linarith [h.nonneg]),
    h.charts.lower h.nonneg ha hab⟩

namespace TestSource

/-- Forget part of the Hölder exponent while retaining the same form. -/
def lower (P : BackgroundScale) (ν : ℝ) {α β : ℝ} (ha : 0 < α) (hab : α < β) :
    TestSource P ν β →L[ℝ] TestSource P ν α :=
  let L : TestSource P ν β →ₗ[ℝ] TestSource P ν α := {
    toFun f := ofBound (f.bound.lower ha hab)
    map_add' f g := by apply toForm_injective P ν α; simp
    map_smul' t f := by apply toForm_injective P ν α; simp }
  L.mkContinuous 2 (fun f => ofBound_norm_le (f.bound.lower ha hab))

@[simp] theorem lower_apply (ha : 0 < α) (hab : α < β) (f : TestSource P ν β) :
    toForm (lower P ν ha hab f) = toForm f := rfl

theorem lower_norm_le (ha : 0 < α) (hab : α < β) (f : TestSource P ν β) :
    ‖lower P ν ha hab f‖ ≤ 2 * ‖f‖ :=
  ofBound_norm_le (f.bound.lower ha hab)

theorem norm_le_two (P : BackgroundScale) (ν : ℝ) (ha : 0 < α) (hab : α < β) :
    ‖lower P ν ha hab‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (lower_norm_le ha hab)

theorem lower_injective (P : BackgroundScale) (ν : ℝ) (ha : 0 < α) (hab : α < β) :
    Injective (lower P ν ha hab) := by
  intro f g h
  apply toForm_injective P ν β
  simpa only [lower_apply] using congrArg (toForm (P:=P) (ν:=ν) (α:=α)) h

@[simp] theorem lower_lower (ha : 0 < α) (hab : α < β) (hbc : β < γ)
    (f : TestSource P ν γ) :
    lower P ν ha hab (lower P ν (ha.trans hab) hbc f) = lower P ν ha (hab.trans hbc) f :=
  toForm_injective P ν α rfl

end TestSource
end RealGeometry
end Ricci5.Kummer
