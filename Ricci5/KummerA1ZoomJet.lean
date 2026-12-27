import Ricci5.KummerA1Zoom

/-! # All ordered parabolic derivatives under substitution and constant scaling -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem Smooth.zoom_jet [OpenD D] (f : Smooth D F) (w : Word) (z : Y) :
    EqOn (jet (F ∘ zoom z) w) (fun y => rad z^degree w * jet F w (zoom z y)) ((zoom z) ⁻¹' D) := by
  let _ : OpenD ((zoom z) ⁻¹' D) := ⟨(domain_open D).preimage (zoom_smooth z).continuous⟩
  induction w with
  | nil => intro y _; simp
  | cons i w ih =>
    intro y v
    have t := pd_congr ih i v
    simp only [jet_cons, degree_cons]
    rw [t.trans (((f.word w).zoomed z).pscale (rad z^degree w) i v),(f.word w).zoom_pd _ v,pow_add]
    ring

theorem Smooth.jet_mul [OpenD D] (f : Smooth D F) (w : Word) (c : ℝ) :
    EqOn (jet (fun y => c * F y) w) (fun y => c * jet F w y) D := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    intro y v
    exact (pd_congr ih i v).trans ((f.word w).pscale _ _ v)

theorem Smooth.on_model [OpenD D] (f : Smooth D F) (g : Good D z)
    (v : y ∈ modelBox) (w : Word) :
    jet (F ∘ zoom z) w y = rad z^degree w * jet F w (zoom z y) :=
  f.zoom_jet w z (g.inside (zoom_mem z v))

theorem zoom_weight (u : 0 < r) (q c : ℝ) (n : ℕ) :
    r^n * (c*r^(q-n)) = c*r^q := by
  rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add u,add_sub_cancel]

theorem zoom_diff_weight (u : 0 < r) (v : 0 < h) (q c p : ℝ) (n : ℕ) :
    r^n * ((c*r^(q-n-p)) * (r*h)^p) = c*r^q*h^p := by
  rw [Real.mul_rpow u.le v.le,← mul_assoc (c * _),mul_assoc c,← Real.rpow_add u,sub_add_cancel,
    ← mul_assoc,zoom_weight u]

end Ricci5.Kummer.AxisChart
