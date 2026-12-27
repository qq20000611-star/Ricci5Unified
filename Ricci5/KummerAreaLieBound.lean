import Ricci5.KummerRaisedLie
import Ricci5.KummerRelativeBounds
import Ricci5.KummerConnectionPair
import Ricci5.KummerForwardLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The Lie correction of a raised one-form is controlled on the
closed half-ball, including its full scaled Hölder oscillation.
The uniform constant is chosen before the cut scale and chart system. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change
open LocalMetric.OrthogonalSlice (lieMetric)
open LocalMetric.ShiftedSlice

theorem metric_pair_lie_bound {g n : MetricField} {o : E} {s α ε K B : ℝ}
    {w : E → E} (h : MetricPair g n (closedBall o s) s α ε K)
    (hs : 0 < s) (le : s ≤ 1) (ha : 0 < α) (hb : α < 1)
    (hw : OnBall w o s α B) (i j : I) :
    Box (closedBall o s) s α (fun x => raisedLie g w x i j)
      (4*(1 + 8*connectionPairCost K)*B) := by
  have c := h.connection
  have b := hw.forward_combined hs.le hs.le le ha hb
  have grad (k l : I) : Box (closedBall o s) s α (fun x => gradOne g w x k l)
      ((1 + 8*connectionPairCost K)*(2*B)) := by
    rw [show (1 + 8*connectionPairCost K)*(2*B) =
      2*B + 4*(2*connectionPairCost K*(2*B)) by ring]
    exact ((b l).2 k).sub (Box.sum
      (fun a => (c.gamma a k l).left.mul (b a).1 hs.le) hs.le) hs.le
  apply (((grad i j).add (grad j i) hs.le).mono (le_of_eq (by ring))).of_eqOn
  intro x hx
  have hu (a : I) : ContDiffAt ℝ 2 (entries w a) x := (contDiffAt_pi.mp (hw.reg x hx)) a
  exact congrArg (fun M : Square => M i j) (raisedLie_eq (h.regLeft x hx) hu).symm

theorem area_lie_bound {α δ : ℝ} (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ b ∈ closedBall (1:ℝ) (1/2), ∀ y {w : E → E} {B : ℝ},
        OnBall w (p y).center (δ/2) α B → ∀ i j : I,
          Box (closedBall (p y).center (δ/2)) (δ/2) α
            (fun x => lieMetric (areaPath P p b y) (raisedOne (areaPath P p b y) w) x i j)
            (K*B) := by
  obtain ⟨r,C,_,hr,hC,_,bounds⟩ := area_metric_bounds ha hb hd le
  have nn := connectionPairCost_nonneg (show 0 ≤ 2*C by positivity)
  refine ⟨r,4*(1 + 8*connectionPairCost (2*C)),hr,by positivity,?_⟩
  intro P p small valid b hit y w B hw i j
  have near := (bounds small valid).1 b hit (dist b 1) le_rfl
  have pair := near.control valid hd (le.trans (by norm_num)) ha hb dist_nonneg y
  exact metric_pair_lie_bound pair (half_pos hd) (by linarith) ha hb hw i j

end Ricci5.Kummer.RealGeometry
