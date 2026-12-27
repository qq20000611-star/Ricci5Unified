import Ricci5.KummerB2DivChange
import Ricci5.KummerB2Harmonic

/-! # Vector fields on the cover and localization by a scalar function -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Y ι : Type*} [TopologicalSpace Y] {R : ℝ} {site : Y → ι}

namespace Cover
variable (C : Cover R site)

open Schauder.SecondOrder.Change
open MeasureTheory
variable {g : ι → X → Mx} {W : ι → X → X} {φ : Y → ℝ}

structure Vector (g : ι → X → Mx) (W : ι → X → X) : Prop where
  reg : ∀ i x, x ∈ ball (0:X) R → RegularAt (g i) x
  smooth : ∀ i x, x ∈ ball (0:X) R → ContDiffAt ℝ 2 (W i) x
  change : ∀ i k x, x ∈ ball (0:X) R → C.chart i x ∈ C.patch k →
    MetricChangeAt (g i) (g k) (C.Tr i k) x ∧
    lowerField (g i) (W i) =ᶠ[𝓝 x] pullForm (C.Tr i k) (lowerField (g k) (W k))

def times (φ : Y → ℝ) (W : ι → X → X) (i : ι) (x : X) := φ (C.chart i x) • W i x

def div (g : ι → X → Mx) (W : ι → X → X) (i : ι) := vectorDiv (g i) (W i)

variable {C}
namespace Vector
variable (b : C.Vector g W)
include b

theorem multiply (a : C.Smooth φ) : C.Vector g (C.times φ W) := by
  refine ⟨b.reg,fun i x h => ((a _ _ h).of_le (by simp)).smul (b.smooth _ _ h),?_⟩
  intro i k x hx e
  obtain ⟨r,t⟩ := b.change i k x hx e
  refine ⟨r,?_⟩
  filter_upwards [C.switch hx e,t] with y d u
  simp only [lowerField,pullForm,times,Matrix.mulVec_smul,d.2.2.1]
  exact congrArg (φ (C.chart i y) • ·) u

theorem compatible [FlatShape] : C.Compatible (div g W) := by
  intro i k x h e
  obtain ⟨r,t⟩ := b.change i k x h e
  exact Local.div_change r (b.smooth i x h) (b.smooth k _ (C.in_image e).1) t

theorem continuous [FlatShape] : Continuous (read (site:=site) (div g W)) := by
  apply b.compatible.cont
  intro i x hx
  have a := b.reg i x hx
  have s := contDiffAt_pi.mp (b.smooth i x hx)
  have r j := (s j).differentiableAt (by norm_num)
  unfold div vectorDiv
  exact (DifferentiableAt.fun_sum fun j _ => (jet_diff (s j) j).fun_add
    (DifferentiableAt.fun_sum fun k _ => (gamma_diff a j j k).fun_mul (r k))).continuousAt

end Vector

theorem div_zero {i x} (hz : W i =ᶠ[𝓝 x] 0) : div g W i x = 0 := by
  have e j : (fun y => W i y j) =ᶠ[𝓝 x] fun _ => 0 := hz.mono fun _ a => congrFun a j
  simp [div,vectorDiv,partial_germ_eq (e _),hz.self_of_nhds]

end Cover
end Ricci5.Kummer.AxialGauge
