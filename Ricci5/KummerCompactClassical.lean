import Ricci5.KummerClassicalFrame
import Mathlib.Topology.Instances.Matrix

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A common interior estimate with moving centres and arbitrary
positive definite central matrices. Compactness selects one limiting
matrix. Its frame suffices for the whole extracted tail. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice ChartCompactness

theorem ClassicalChart.recenter {m : MetricField} {u : E → E} {o p : E}
    {s R α U J L : ℝ} (h : ClassicalChart m u 1 o R α U J L)
    (hs : 0 < s) (fit : dist p o + s ≤ R) (ha : 0 ≤ α) :
    ClassicalChart m u 1 p s α U J L := by
  have le : s ≤ R := by linarith [dist_nonneg (x:=p) (y:=o)]
  have sub : closedBall p s ⊆ closedBall o R := by
    intro x hx
    exact mem_closedBall.mpr ((dist_triangle x p o).trans (by linarith [mem_closedBall.mp hx]))
  obtain ⟨B,b⟩ := h.finite
  exact ⟨⟨B,fun x hx => b.value _ (sub hx),fun x hx => b.reg _ (sub hx),
    fun x hx => b.grad _ (sub hx),fun x hx => b.second _ (sub hx),
    fun x hx y hy => b.osc _ (sub hx) _ (sub hy)⟩,
    fun x hx => h.value _ (sub hx),fun x hx => h.regular _ (sub hx),
    fun x hx => h.smooth _ (sub hx),h.connection.restrict sub hs.le le ha,
    fun j => (h.forcing j).restrict sub hs.le le ha⟩

set_option maxHeartbeats 1800000 in
theorem compact_classical {S : Set E} {K : Set Square} (cs : IsCompact S)
    (ck : IsCompact K) (pos : ∀ A ∈ K, A.PosDef)
    {R α : ℝ} (hr : 0 < R) (ha : 0 < α) (hb : α < 1) (U J L : ℝ) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ o ∈ S, ∀ (m : MetricField) (u : E → E),
      (∀ x ∈ closedBall o R, m x ∈ K) →
      ClassicalChart m u 1 o R α U J L → OnBall u o s α C := by
  by_contra bad
  push Not at bad
  choose o ho g u mem data fail using fun n : ℕ =>
    bad (1/((n:ℝ)+1)) ((n:ℝ)+1) (by positivity) (by positivity)
  obtain ⟨p,_,φ,mono,lim⟩ := cs.tendsto_subseq ho
  have near : ∀ᶠ n in atTop, dist p (o (φ n)) < R/2 :=
    (Metric.tendsto_nhds.mp lim _ (half_pos hr)).mono fun n hn => by
      rwa [dist_comm]
  have hit : ∀ᶠ n in atTop, g (φ n) p ∈ K :=
    near.mono fun n hn => mem _ _ (mem_closedBall.mpr (by linarith))
  let _ : FirstCountableTopology Square := inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 4 → ℝ))
  obtain ⟨A,hA,ψ,mono',conv⟩ := ck.tendsto_subseq' hit.frequently
  let θ := φ ∘ ψ
  have top : Tendsto θ atTop atTop := (mono.comp mono').tendsto_atTop
  have charts : ∀ᶠ n in atTop, ClassicalChart (g (θ n)) (u (θ n)) 1 p (R/2) α U J L := by
    filter_upwards [mono'.tendsto_atTop.eventually near] with n hn
    exact (data _).recenter (half_pos hr) (by dsimp [θ]; linarith) ha.le
  have tests := Frame.original_classical_tests (m:=g ∘ θ) (b:=u ∘ θ)
    (frame_unit (pos A hA)) ha (half_pos hr) charts
  obtain ⟨r,C,hp,b⟩ := ClassicalTests.interior ha hb (pos A hA) conv tests
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp top
  have small : Tendsto (fun n => 1 / ((θ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp top
  obtain ⟨n,bn,cn,rn,pn⟩ := (b.and ((big.eventually (eventually_ge_atTop C)).and
    ((small.eventually (gt_mem_nhds (half_pos hp))).and
      (Metric.tendsto_nhds.mp (lim.comp mono'.tendsto_atTop) _ (half_pos hp))))).exists
  change C ≤ (θ n : ℝ) at cn
  change 1 / ((θ n : ℝ) + 1) < r/2 at rn
  change dist (o (θ n)) p < r/2 at pn
  have sub : closedBall (o (θ n)) (1/((θ n:ℝ)+1)) ⊆ closedBall p r := by
    intro x hx
    exact mem_closedBall.mpr ((dist_triangle x (o (θ n)) p).trans (by linarith [mem_closedBall.mp hx]))
  have up : C ≤ (θ n : ℝ) + 1 := by linarith
  exact fail (θ n) ⟨fun x hx => (bn.value _ (sub hx)).trans up,fun x hx => bn.reg _ (sub hx),
    fun x hx => (bn.grad _ (sub hx)).trans up,fun x hx => (bn.second _ (sub hx)).trans up,
    fun x hx y hy => (bn.osc _ (sub hx) _ (sub hy)).trans
      (mul_le_mul_of_nonneg_right up (Real.rpow_nonneg dist_nonneg _))⟩

end Ricci5.Kummer.Schauder.SecondOrder
