import Ricci5.KummerHorizonRadial

/-! # Polarization of the normalized end profile, including its boundary value -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

def standard := stack euclid

def delta (f : C2 → ℝ) (j : J) :=
  let i := lateral (e j.val.1)
  let k := lateral (e j.val.2)
  (f (i+k) - f i - f k)/2

omit [FlatShape] in
theorem stacked {M : Mark.Tensor} (h : Mark.Symm M) (j : J) :
    stack M j = height (e j.val.1)*height (e j.val.2) + delta (fun x => M x x) j := by
  rw [←key_of j,←value_e (stack M),value_stack h,h.polar,key_of]
  rfl

def profile (a b : ℝ) (v : Spin) (q : C2) : Fibre :=
  fun j => standard j + b * (Radial.cutoff (a * flatNorm q) * delta (metricTail v b q) j)

theorem boundary (a : ℝ) (v : Spin) (q : C2) : profile a 0 v q = standard := by
  ext; simp [profile]

theorem surface (h : Band v) (k : 0 < r) (m : 128 * scale v < flatNorm (r • q)) (S : ℝ) :
    stack (metric S v (r • q)) = profile (r^2/S) (cost v r) (face v) q := by
  funext j
  simp only [profile,standard,stacked (symmetric _ _ _),stacked euclid_symm,delta,
    diag h k m,euclid_diag]
  ring

end Ricci5.Horizon
