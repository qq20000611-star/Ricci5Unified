import Ricci5.KummerFoliationAcceleration

/-! # Derivation of the full shifted TT splitting from true slice equations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {H P : Space X → Form X} {W : Space X → X} {p : Space X} {x y z : X}
  {A : Space X → Sharp X} {I : Type*} [Fintype I] {f : Frame X I}

variable (d : ContDiffAt ℝ 2 H p) (k : ContDiffAt ℝ 2 W p)
include d k

theorem exact (s : ∀ᶠ q in 𝓝 p, Mark.Symm (H q))
    (m : ∀ᶠ q in 𝓝 p, Spatial.Model f (spatial (leaf H q.1) q.2) (A q)
      (spatial (leaf (move H W) q.1) q.2)) :
    (drift W p).Exact f 1 (A p) (bundleJet H p) := by
  have l := m.self_of_nhds
  have u : (bundleJet H p).leaf.Metric (A p) := by rw [restrict d]; exact l.metric
  have n : ∀ᶠ q in 𝓝 p, DualAt (bundleJet H q).leaf.val (A q) := by
    filter_upwards [m,d.eventually (by simp)] with y g z
    rw [restrict z]; exact ⟨g.metric.left,g.metric.right⟩
  have r : ∀ᶠ q in 𝓝 p,
      f.trace (A q) ((drift W q).firstForm (bundleJet H q)) = 0 :=
    m.mono fun _ h => h.trace
  have dv : ∀ z, (drift W p).divergence (bundleJet H p) (A p) f z = 0 :=
    fun z => (divergence d k f _ z).trans (l.div z)
  exact ⟨one_pos,orthogonal d s,(regular_drift k).sym,u,
    by rw [restrict d]; exact l.flat,(regular_drift k).transverse (stack_smooth d) u n r dv⟩

omit k in
theorem time_evaluation (V : Space X → X) (x y : X) :
    Shift.timeHH (fderiv ℝ H p axis) (V p) (fderiv ℝ V p) (bundleJet H p) x y =
      move H V p x y := by
  have a := d.differentiableAt (by norm_num)
  rw [Shift.timeHH,formula a,vertical_d a,vertical,vertical]

end Ricci5.Foliation
