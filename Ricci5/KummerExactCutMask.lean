import Ricci5.KummerCapTestFeedback

/-! # A signed cutoff preserving two independent radial moments -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.ExactCut

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

def blend (x y z : ℝ) := x/3825 + (-272/3825)*y + (4096/3825)*z

def shape (s : ℝ) := blend (cutoff s) (cutoff (s/2)) (cutoff (s/4))
def mask (R r : ℝ) := shape (2*r/R)
def flux (a R r : ℝ) :=
  blend (errorFactor a R r) (errorFactor a (2*R) r) (errorFactor a (4*R) r)

theorem mask_eq (R r : ℝ) : mask R r = blend (cut R r) (cut (2*R) r) (cut (4*R) r) := by
  unfold mask shape cut
  rw [div_div,div_div,mul_comm R 2,mul_comm R 4]

theorem shape_smooth : ContDiff ℝ ∞ shape := by
  have c : ContDiff ℝ ∞ cutoff := cutoff_smooth
  unfold shape blend
  exact ((c.div_const _).add (contDiff_const.mul (c.comp (contDiff_id.div_const _)))).add
    (contDiff_const.mul (c.comp (contDiff_id.div_const _)))

theorem mask_smooth (R : ℝ) : ContDiff ℝ 1 (mask R) :=
  (shape_smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp
    ((contDiff_const.mul contDiff_id).div_const _)

theorem full (h : 0 < R) (q : r ≤ R/2) : mask R r = 1 := by
  rw [mask_eq,cut_full h q,cut_full (by positivity : 0 < 2*R) (by linarith),
    cut_full (by positivity : 0 < 4*R) (by linarith)]
  norm_num [blend]

theorem shape_off (h : 8 < s) : shape s = 0 := by
  rw [shape,cutoff_outer (by linarith : 2 ≤ s),cutoff_outer (by linarith : 2 ≤ s/2),
    cutoff_outer (by linarith : 2 ≤ s/4)]
  norm_num [blend]

theorem outer (h : 0 < R) (q : 4*R < r) : mask R r = 0 :=
  shape_off ((lt_div_iff₀ h).mpr (by linarith))

theorem flux_off (h : 0 < R) (q : r ∉ Icc (R/2) (4*R)) : flux a R r = 0 := by
  rw [flux,off (r:=r) h (fun s => q ⟨s.1,by linarith [s.2]⟩),
    off (r:=r) (by positivity : 0 < 2*R) (fun s => q ⟨by linarith [s.1],by linarith [s.2]⟩),
    off (r:=r) (by positivity : 0 < 4*R) (fun s => q ⟨by linarith [s.1],s.2⟩)]
  norm_num [blend]

end Ricci5.ExactCut
