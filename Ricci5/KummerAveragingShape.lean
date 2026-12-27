import Ricci5.KummerTrackingArithmetic

/-! # Freezing the radial variable at the central scale -/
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

structure Gauge (p : Ultrafilter ℕ) (T α : ℝ) (A : ℕ → ℝ) (f₀ : ℕ → Field) (z : Y)
    : Prop extends Frame p T A f₀ z where
  control : Controlled p T α (fun i y => f₀ i y / A i^2) z

def micro (A : ℕ → ℝ) (o : ℕ → EulerShell) (n : ℕ) := A n / radius (A n) (o n)
def macroScale (A : ℕ → ℝ) (o : ℕ → EulerShell) (n : ℕ) :=
  radius (A n) (o n) / Real.sqrt (A n)

theorem Frame.inner (h : Frame p T A f₀ z) (o : ℕ → EulerShell) :
    ∃ c ∈ Icc (0:ℝ) 1, Tendsto (micro A o) p (𝓝 c) :=
  ultra_compact isCompact_Icc (Eventually.of_forall fun i =>
    ⟨div_nonneg (h.pos i).le (positive (h.pos i) (o i)).le,
      (div_le_one (positive (h.pos i) (o i))).mpr (low (h.pos i) _)⟩)

theorem Frame.outer (h : Frame p T A f₀ z) (b₀ : ∀ᶠ i in p, NearBand A o i) :
    ∃ c ∈ Icc (0:ℝ) 5, Tendsto (macroScale A o) p (𝓝 c) :=
  ultra_compact isCompact_Icc (b₀.mono fun i t =>
    ⟨div_nonneg (positive (h.pos i) _).le (Real.sqrt_nonneg _),
      (div_le_iff₀ (Real.sqrt_pos.mpr (h.pos i))).mpr t.2⟩)

theorem rad_power (h : 0 < a) (q : EulerShell) (b : ℝ) :
    (rad b q.1 / radius a q)^4 = 1 + ((b/a^2)^2-1)*(a/radius a q)^4 := by
  rw [div_pow,ALE.rad_four,div_pow]
  have j := positive h q
  field_simp
  unfold radius
  rw [ALE.rad_four]
  ring

theorem fourth (h : 0 < a) : opening (a^4) = a := by
  rw [opening,show 4 = 2*2 from rfl,pow_mul,Real.sqrt_sq (sq_nonneg a),Real.sqrt_sq h.le]

theorem opening_scale (h : 0 < a) (j : 0 < b) :
    opening b / Real.sqrt a = opening (b/a^2) := by
  rw [opening,opening,Real.sqrt_div j.le,Real.sqrt_sq h.le,Real.sqrt_div (Real.sqrt_nonneg _)]

end Ricci5.Averaging
