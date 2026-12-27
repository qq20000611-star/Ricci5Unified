import Ricci5.KummerPairedBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Row estimates give paired Hölder estimates on all components of
two metric jets. The row difference retains its own small bound when
passing to coordinate derivatives. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice ChartCompactness

private theorem row_jet_sub (op : SpatialJet 4) {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    op.eval (fun y => f y - g y) x = op.eval f x - op.eval g x := by
  have h := op.eval_add (f:=fun y => f y - g y) (hf.sub hg) hg
  rw [show (fun y => f y - g y + g y) = f from funext fun y => sub_add_cancel _ _] at h
  exact eq_sub_of_add_eq h.symm

variable {o : E} {s α K ε : ℝ}

private theorem row_jet_box {v : E → E} (h : OnBall v o s α K)
    (hs : 0 < s) (hs1 : s ≤ 1) (ha : 0 < α) (hb : α < 1)
    (k : I) (op : SpatialJet 4) :
    Box (closedBall o s) s α (op.eval (entries v k)) (2*K) := by
  cases op with
  | value => exact (h.forward_combined hs.le hs.le hs1 ha hb k).1
  | first a => exact (h.forward_combined hs.le hs.le hs1 ha hb k).2 a
  | second a b =>
    have high := h.forward_second hs.le hs.le hs1 ha k a b
    exact high.mono (by linarith [high.nonneg])

theorem MetricPair.of_rows {m n : MetricField}
    (hs : 0 < s) (hs1 : s ≤ 1) (ha : 0 < α) (hb : α < 1) (he : 0 ≤ ε)
    (rm : ∀ x ∈ closedBall o s, RegularAt m x) (rn : ∀ x ∈ closedBall o s, RegularAt n x)
    (im : ∀ x ∈ closedBall o s, ∀ i k : I, |(m x)⁻¹ i k| ≤ K)
    (in' : ∀ x ∈ closedBall o s, ∀ i k : I, |(n x)⁻¹ i k| ≤ K)
    (lm : ∀ i : I, OnBall (fun x k => m x i k) o s α K)
    (ln : ∀ i : I, OnBall (fun x k => n x i k) o s α K)
    (diff : ∀ i : I, OnBall (fun x k => m x i k - n x i k) o s α (K*ε)) :
    MetricPair m n (closedBall o s) s α ε (2*K) := by
  have hk : 0 ≤ K := (abs_nonneg _).trans (im o (mem_closedBall_self hs.le) 0 0)
  have larger : K ≤ 2*K := by linarith
  have pair (i k : I) (op : SpatialJet 4) : PairedBox (closedBall o s) s α ε
      (op.eval (fun x => m x i k)) (op.eval (fun x => n x i k)) (2*K) := by
    refine ⟨row_jet_box (lm i) hs hs1 ha hb k op,row_jet_box (ln i) hs hs1 ha hb k op,?_⟩
    rw [mul_assoc]
    apply (row_jet_box (diff i) hs hs1 ha hb k op).of_eqOn
    intro x hx
    exact row_jet_sub op ((rm x hx).smooth i k) ((rn x hx).smooth i k)
  exact ⟨hs.le,he,rm,rn,fun x hx i k => (im x hx i k).trans larger,
    fun x hx i k => (in' x hx i k).trans larger,fun i k => pair i k .value,
    fun i k a => pair i k (.first a),fun i k a b => pair i k (.second a b)⟩

end Ricci5.Kummer.Schauder.SecondOrder

