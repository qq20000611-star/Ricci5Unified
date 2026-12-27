import Ricci5.KummerHorizonAnnulus

/-! # Normalized radial rotations through the zero rotation parameter -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Twisted

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open Mark Collar
variable [FlatShape] {x y : E} {t r a b S T α η : ℝ} {q w : C2} {v u : Spin} {z : Y}

abbrev Rotation := Spin × ℝ
def param (p : Rotation) := p.2⁻¹ • guide p.1
def unwind (p : Rotation) (q : C2) := if 0 < p.2 then back (param p) q else q
def wind (p : Rotation) (q : C2) := if 0 < p.2 then go (param p) q else q

variable {p : Rotation}
omit [FlatShape] in
theorem allowed (h : Band p.1) (k : 0 < p.2) : Band (param p) :=
  (guide_band h).rescale (inv_pos.mpr k)

theorem stable (h : Band p.1) (q : C2) :
    flatNorm (unwind p q) = flatNorm q ∧ flatNorm (wind p q) = flatNorm q := by
  by_cases k : 0 < p.2
  · simp only [wind,unwind,ite_eq_left k]
    exact ⟨(allowed h k).back_mass q,(allowed h k).go_mass q⟩
  simp [wind,unwind,k]

omit [FlatShape] in
theorem inverse (h : Band p.1) (q : C2) :
    unwind p (wind p q) = q ∧ wind p (unwind p q) = q := by
  by_cases k : 0 < p.2
  · simp only [wind,unwind,ite_eq_left k]
    exact ⟨(allowed h k).inverse q,(allowed h k).other q⟩
  simp [wind,unwind,k]

theorem unchanged (h : Band p.1) (a : p.2 * flatNorm q < 64 * scale p.1) :
    unwind p q = q ∧ wind p q = q := by
  by_cases k : 0 < p.2
  · have m : flatNorm q < magnitude (param p) := by
      rw [param,magnitude_scale _ (inv_pos.mpr k),guide_area h,lt_inv_mul_iff₀ k]
      exact a
    simp only [wind,unwind,ite_eq_left k]
    exact ⟨((allowed h k).inner m).2.eq_of_nhds,((allowed h k).inner m).1.eq_of_nhds⟩
  simp [wind,unwind,k]

omit [FlatShape] in
theorem relation (h : Band v) (a₀ : 0 < a) (k : 0 < r) :
    guide (a^2 • v) = r^2 • param (v,r^2/a) := by
  rw [guide,scale_rescale _ a₀,smul_smul,param,guide]
  simp only [smul_smul]
  congr 1
  have := h.scale_pos
  field_simp

end Ricci5.Twisted
