import Ricci5.KummerAveragingLeak

/-! # Normalized Euler labels stay in one of two compact smooth sectors -/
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

def normalized (r : ℝ) (q : EulerShell) := coords (q.1/r^2,q.2)
def unit (a : ℝ) (q : EulerShell) := normalized (radius a q) q

theorem radius_at (e : x ∈ chart 0) (d₀ : Bool) : radiusSq (point d₀ x) = x 0 := by
  cases d₀
  · exact EndLocal.radius e
  rw [BoltFrame.switch e,radiusSq_change (BoltFrame.first_ne e),EndLocal.radius e]

omit [FlatShape] in
theorem smaller (_h : 0 < a) (q : EulerShell) : q.1 ≤ radius a q ^ 2 := by
  rw [radius,ALE.rad_sq]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

omit [FlatShape] in
theorem regular (e : coords q ∈ ALE.box) (h : 0 < r) :
    normalized r q ∈ ALE.box := by
  have k : 0 < q.1 := e.1.1
  exact ⟨⟨div_pos k (sq_pos_of_pos h),e.1.2⟩,e.2⟩

omit [FlatShape] in
theorem band (e : coords q ∈ ALE.box) (h : 0 < a) :
    unit a q ∈ Transverse.band :=
  Transverse.band_mem (regular e (positive h q)) ((div_le_one
    (sq_pos_of_pos (positive h q))).mpr (smaller h q))

omit [FlatShape] in
theorem Frame.sector (h : Frame p T A f₀ z) (l : ∀ᶠ n in p, NearBand A o n) :
    ∃ d₀ x, den d₀ x ≠ 0 ∧ Tendsto (fun n => unit (A n) (o n)) p (𝓝 x) := by
  obtain ⟨x,j,u⟩ := ultra_compact (p:=p) (u:=fun n => unit (A n) (o n))
    Transverse.compact (l.mono fun n b => band b.1 (h.pos _))
  refine ⟨Transverse.side x,x,?_,u⟩
  have r := (Transverse.sector_side j).2
  intro m
  change 1/2 ≤ den (Transverse.side x) x ^ 2 at r
  norm_num [m] at r

end Ricci5.Averaging
