import Ricci5.KummerPairedBox
import Ricci5.KummerForwardLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The difference of two rough Laplacians is controlled by the
differences of the inverse metrics, connection coefficients and their
first derivatives, all tested at the radius of the same ball. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

variable {m n : MetricField} {v : E → E} {S : Set E} {o : E}
    {s t α ε L M B : ℝ}

def roughPairCost (L : ℝ) := 64*L + 4096*L^2*(2+16*L)

theorem roughPairCost_nonneg (h : 0 ≤ L) : 0 ≤ roughPairCost L := by
  unfold roughPairCost
  positivity

namespace ConnectionPair

private theorem unit_inverse (h : ConnectionPair m n S t α ε L) (i k : I) :
    PairedBox S t α ε (fun x => 1*(m x)⁻¹ i k) (fun x => 1*(n x)⁻¹ i k) L := by
  simpa only [one_mul] using h.inverse i k

theorem covariant (h : ConnectionPair m n S t α ε L)
    (b : Combined v S t α M) (k j : I) :
    PairedBox S t α ε (fun x => gradOne m v x k j) (fun x => gradOne n v x k j)
      ((1+16*L)*M) := by
  rw [show (1+16*L)*M = M + 4*(4*L*M) by ring]
  exact (PairedBox.same ((b j).2 k) h.small).sub
    (PairedBox.sum (fun l => (h.gamma l k j).mul (PairedBox.same (b l).1 h.small) h.scale)
      h.scale) h.scale

theorem remainder (h : ConnectionPair m n S t α ε L)
    (b : Combined v S t α M) (i k j : I) :
    PairedBox S t α ε (SecondOrder.remainder m v i k j) (SecondOrder.remainder n v i k j)
      (32*L*(2+16*L)*M) := by
  have a := PairedBox.sum (fun l =>
    (h.derivative l k j i).mul (PairedBox.same (b l).1 h.small) h.scale) h.scale
  have d := PairedBox.sum (fun l =>
    (h.gamma l k j).mul (PairedBox.same ((b l).2 i) h.small) h.scale) h.scale
  have z := PairedBox.sum (fun l => (h.gamma l i k).mul (h.covariant b l j) h.scale) h.scale
  have w := PairedBox.sum (fun l => (h.gamma l i j).mul (h.covariant b k l) h.scale) h.scale
  rw [show 32*L*(2+16*L)*M = 4*(4*L*M) + 4*(4*L*M) +
    4*(4*L*((1+16*L)*M)) + 4*(4*L*((1+16*L)*M)) by ring]
  exact ((a.add d h.scale).add z h.scale).add w h.scale

theorem lower (h : ConnectionPair m n S t α ε L) (b : Combined v S t α M) (j : I) :
    PairedBox S t α ε (SecondOrder.lower m 1 v j) (SecondOrder.lower n 1 v j)
      (2048*L^2*(2+16*L)*M) := by
  rw [show 2048*L^2*(2+16*L)*M = 4*(4*(4*L*(32*L*(2+16*L)*M))) by ring]
  exact PairedBox.sum (fun i => PairedBox.sum
    (fun k => (h.unit_inverse i k).mul (h.remainder b i k j) h.scale) h.scale) h.scale

/-- A single coefficient difference contributes a factor ε throughout
the scaled estimates for the complete second-order equation. -/
theorem rough_difference (h : ConnectionPair m n (closedBall o s) s α ε L)
    (b : OnBall v o s α B) (hs : 0 < s) (le : s ≤ 1) (ha : 0 < α) (hb : α < 1)
    (hm : ∀ x ∈ closedBall o s, RegularAt m x) (hn : ∀ x ∈ closedBall o s, RegularAt n x)
    (j : I) :
    Box (closedBall o s) s α (fun x => roughOne m v x j - roughOne n v x j)
      (roughPairCost L * ε * B) := by
  have high : PairedBox (closedBall o s) s α ε (leading m 1 v j) (leading n 1 v j)
      (4*(4*(4*L*B))) :=
    PairedBox.sum (fun i => PairedBox.sum (fun k =>
      (h.unit_inverse i k).mul
        (PairedBox.same (b.forward_second hs.le hs.le le ha j k i) h.small) hs.le) hs.le) hs.le
  have low := h.lower (b.forward_combined hs.le hs.le le ha hb) j
  rw [show roughPairCost L * ε * B =
    (4*(4*(4*L*B)) + 2048*L^2*(2+16*L)*(2*B))*ε by unfold roughPairCost; ring]
  apply (high.sub low hs.le).diff.of_eqOn
  intro x hx
  have hv (l : I) : ContDiffAt ℝ 2 (entries v l) x := contDiffAt_pi.mp (b.reg x hx) l
  simp only [leading_eq (hm x hx) hv,leading_eq (hn x hx) hv,one_mul,add_sub_cancel_right]

end ConnectionPair
end Ricci5.Kummer.Schauder.SecondOrder
