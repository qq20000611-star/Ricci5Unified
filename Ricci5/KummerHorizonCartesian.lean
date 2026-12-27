import Ricci5.KummerHorizonSmoothEnergy
import Ricci5.KummerHorizonProfiles

/-! # The complete untwisted exterior profile in Cartesian parameters -/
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

open Kummer.Forms
open scoped Quaternion InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A B : V → ℝ} {D : V → Spin} {Q : V → C2} {p : V}

def plain (a : ℝ) (v : Spin) (q : C2) : Fibre :=
  fun j => standard j + Radial.cutoff (a*flatNorm q) * delta (energy v q) j

theorem plain_zero (a : ℝ) (q : C2) : plain a 0 q = standard := by
  have e : ∀ w, energy 0 q w = 0 := by
    intro w
    have a : axis 0 q w = 0 := by
      change ⟪pure 0 * quat q,quat w⟫_ℝ = _
      simp
    simp [energy,fibre,square,a]
  funext j; simp [plain,delta,e]

theorem plain_profile (h : Band v) (q : C2) (a : ℝ) :
    plain a v q = profile a (square v) (face v) q := by
  have e : metricTail (face v) (square v) q = metricTail v (square v) q := by
    funext w; simp only [metricTail,face_lift h]
  funext j
  simp only [profile,plain,delta,e,←energy_eq h]
  ring

theorem plain_surface (h : Band v) (k : 0 < r) (m : 128 * scale v < flatNorm (r • q)) (S : ℝ) :
    stack (metric S v (r • q)) = plain (r^2/S) ((r^2)⁻¹ • v) q := by
  have d := inv_pos.mpr (sq_pos_of_pos k)
  have e : square ((r^2)⁻¹ • v) = cost v r := by
    rw [square_eq,magnitude_scale _ d,cost]
    field_simp
  have f : face ((r^2)⁻¹ • v) = face v := by
    rw [face,magnitude_scale _ d,mul_inv,smul_smul,mul_right_comm,
      inv_mul_cancel₀ d.ne',one_mul]
    rfl
  rw [surface h k m,plain_profile (h.rescale d),e,f]

theorem plain_smooth (k : 0 < flatNorm (Q p)) (l : ContDiffAt ℝ ∞ A p)
    (n : ContDiffAt ℝ ∞ D p) (g : ContDiffAt ℝ ∞ Q p) :
    ContDiffAt ℝ ∞ (fun y => plain (A y) (D y) (Q y)) p := by
  have a : ContDiffAt ℝ ∞ (fun y => Radial.cutoff (A y * flatNorm (Q y))) p :=
    Radial.cutoff_smooth.contDiffAt.comp _ (f:=fun y => A y * flatNorm (Q y))
      (by unfold flatNorm; fun_prop)
  have d := energy_smooth k n g
  apply contDiffAt_pi.mpr
  intro j
  exact contDiffAt_const.add (a.mul ((((d _).sub (d _)).sub (d _)).div_const 2))

end Ricci5.Horizon
