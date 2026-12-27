import Ricci5.KummerClassicalJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Closedness of the estimates on a fixed closed ball under uniform
approximation of the full jet, retaining the original Hölder constant. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder

theorem OnBall.of_jet_approx {v : E → E} {o : E} {s α C : ℝ}
    (hd : ∀ x ∈ closedBall o s, ContDiffAt ℝ 2 v x)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ w : E → E, OnBall w o s α C ∧
      ∀ x ∈ closedBall o s, ‖fullJet w x - fullJet v x‖ ≤ ε) :
    OnBall v o s α C := by
  choose w h b using fun n : ℕ => approx (1 / ((n:ℝ) + 1)) (by positivity)
  have lim (x : E) (hx : x ∈ closedBall o s) :
      Tendsto (fun n => fullJet (w n) x) atTop (𝓝 (fullJet v x)) := by
    refine (tendsto_iff_dist_tendsto_zero (f:=fun n => fullJet (w n) x)
      (a:=fullJet v x)).mpr ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (dist_eq_norm (fullJet (w n) x) (fullJet v x)).trans_le (b n x hx)
  refine ⟨?_,hd,?_,?_,?_⟩
  · intro x hx
    exact le_of_tendsto (lim x hx).fst_nhds.norm
      (.of_forall fun n => (h n).value x hx)
  · intro x hx
    exact le_of_tendsto (lim x hx).snd_nhds.fst_nhds.norm
      (.of_forall fun n => (h n).grad x hx)
  · intro x hx
    exact le_of_tendsto (lim x hx).snd_nhds.snd_nhds.norm
      (.of_forall fun n => (h n).second x hx)
  · intro x hx y hy
    exact le_of_tendsto ((lim x hx).snd_nhds.snd_nhds.dist (lim y hy).snd_nhds.snd_nhds)
      (.of_forall fun n => (h n).osc x hx y hy)

end Ricci5.Kummer.Schauder.SecondOrder
