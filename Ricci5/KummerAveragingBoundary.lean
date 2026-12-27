import Ricci5.KummerAveragingDirections

/-! # The only limiting location of a label escaping the bolt scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Averaging

open MeasureTheory Kummer.AxisHeat AtlasHeat Parametrix Cylinder Upgrade
open Metric
variable {I : Type*} {l : Filter I} {p : Ultrafilter ℕ}
    {T α t r M : ℝ} {z y : Y} {f g : I → Field} {D : Set Y}

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet hiding Field
open VolumeRead (price)
open ALE (rad amp Spin)
variable {a b w s : ℝ} {q : EulerShell} {A B R g₀ : ℕ → ℝ}
    {o : ℕ → EulerShell} {K : Transverse.Kernel}

variable {f₀ : ℕ → Field} {Q : ℕ → Y → Space4 → Mat4} {g d : ℕ → ℝ}

open Tracking (Track)
open VolumeRead (opening Profile)
variable {c l₀ : ℝ}

open Kummer Kummer.CanonicalForm Kummer.CapMetric
open CapScale (dilate)
open BoltFrame (vector point den angle)
variable [FlatShape] {x v : Space4} {j : Fin 4} {d₀ : Bool} {P : C2}

theorem Frame.front (h : Frame p T A f₀ z) (l : ∀ᶠ n in p, NearBand A o n)
    (u : Tendsto (fun n => unit (A n) (o n)) p (𝓝 x)) (v : den d₀ x ≠ 0)
    (m : Tendsto (micro A o) p (𝓝 0)) :
    radiusSq (point d₀ x) = 1 := by
  let f := fun n => point d₀ (unit (A n) (o n))
  have b : Tendsto (fun n => radiusSq (f n)) p (𝓝 (radiusSq (point d₀ x))) :=
    radiusSq_continuous.continuousAt.tendsto.comp ((BoltFrame.smooth_point v).continuousAt.tendsto.comp u)
  have g := (b.pow 2).add (m.pow 4)
  have j : radiusSq (point d₀ x)^2+(0:ℝ)^4 = 1 := by
    apply tendsto_nhds_unique g
    apply tendsto_const_nhds.congr'
    filter_upwards [l] with n e
    rw [show radiusSq (f n) = (o n).1 / radius (A n) (o n)^2 from
      radius_at (regular e.1 (positive (h.pos _) _)).1 d₀]
    exact (cycle (h.pos _) _).symm
  nlinarith [radiusSq_nonneg (point d₀ x)]

theorem Gauge.vector (h : Gauge p T α A f₀ z)
    (u : Tendsto (fun n => unit (A n) (o n)) p (𝓝 x)) (v : den d₀ x ≠ 0) (j : Fin 4) :
    Track p T α (fun n y => BoltFrame.vector d₀
      (rad (f₀ n y) (o n).1 / radius (A n) (o n)) (unit (A n) (o n)) (Spatial.unit j)) z
      (BoltFrame.vector d₀ 1 x (Spatial.unit j)) :=
  ((h.radial o).prod (Tracking.const u T α z)).comp
    ((BoltFrame.smooth_vector v one_pos _).of_le (by simp))

omit [FlatShape] in
theorem Frame.shrink (h : Frame p T A f₀ z) (l : ∀ᶠ n in p, NearBand A o n)
    (k : 0 < s) : ∀ᶠ n in p, (o n).1 ≤ s := by
  have u := h.small.const_mul 25
  rw [mul_zero] at u
  filter_upwards [l,u.eventually (ge_mem_nhds k)] with n e t
  have j := pow_le_pow_left₀ (positive (h.pos n) _).le e.2 2
  rw [mul_pow,Real.sq_sqrt (h.pos n).le] at j
  exact (smaller (h.pos _) _).trans (j.trans (by norm_num; exact t))

end Ricci5.Averaging
