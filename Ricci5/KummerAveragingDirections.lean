import Ricci5.KummerAveragingSector

/-! # Exact scaling for affine Euler points and tangent vectors -/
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

def scale (r : ℝ) (p : C2) : C2 := (r⁻¹ • p.1,r • p.2)

omit [FlatShape] in
theorem origin (h : 0 < r) (q : EulerShell) (d₀ : Bool) :
    dilate r (point d₀ (normalized r q)) = point d₀ (coords q) := by
  apply Prod.ext
  · rfl
  change (r^2:ℝ) • (↑(q.1/r^2 * den d₀ (coords q)^2) *
    Kummer.EHBolt.phase (coords q 3 + angle d₀ (coords q))) =
    ↑(q.1*den d₀ (coords q)^2) * Kummer.EHBolt.phase (coords q 3 + angle d₀ (coords q))
  rw [Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,←mul_assoc,
    mul_div_cancel₀ _ (sq_pos_of_pos h).ne']

omit [FlatShape] in
theorem horizontal (h : 0 < r) (q : EulerShell) (d₀ : Bool) (s : ℝ) (v : Space4) :
    r⁻¹ • BoltFrame.horizontal d₀ (s/r) (normalized r q) v =
    BoltFrame.horizontal d₀ s (coords q) v := by
  change r⁻¹ • ((_ : ℂ) / (↑(s/r):ℂ)) = (_:ℂ) / (s:ℂ)
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_div,div_div_eq_mul_div]
  have u : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [←mul_div_assoc,mul_left_comm,inv_mul_cancel₀ u,mul_one]
  rfl

omit [FlatShape] in
theorem fibre (h : 0 < r) (q : EulerShell) (d₀ : Bool) (s : ℝ) (v : Space4) :
    r • BoltFrame.fibre d₀ (s/r) (normalized r q) v = BoltFrame.fibre d₀ s (coords q) v := by
  change r • ((2:ℂ) * ↑(s/r) * Kummer.EHBolt.phase (coords q 3 + angle d₀ (coords q)) *
    ((v 0:ℂ)+Complex.I*(v 3:ℂ))) = _
  rw [Complex.real_smul,Complex.ofReal_div,BoltFrame.fibre]
  have u : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp

omit [FlatShape] in
theorem direction (h : 0 < r) (q : EulerShell) (d₀ : Bool) (s : ℝ) (v : Space4) :
    scale r (vector d₀ (s/r) (normalized r q) v) = vector d₀ s (coords q) v := by
  refine Prod.ext (horizontal h q d₀ s v) ?_
  simp only [scale,vector]
  rw [←fibre h q d₀ s v,←horizontal h q d₀ s v,←origin h q d₀]
  have u : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [dilate,coefficient,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
  field_simp


end Ricci5.Averaging
