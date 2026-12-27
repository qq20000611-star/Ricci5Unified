import Ricci5.KummerOnBallCompactness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A pointwise filter limit of an equicontinuous tail is realized by
one subsequence on a whole separable domain. This works even when the
filter itself has no countable basis. -/
noncomputable section
open Set Metric Filter Topology Function

namespace Ricci5.Kummer.ChartCompactness

theorem TailEquicontinuous.subseq_of_filter {X W : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MetricSpace W] {f : ℕ → X → W} {v : X → W}
    {l : Filter ℕ} [l.NeBot] (equi : TailEquicontinuous f) (hl : l ≤ atTop)
    (lim : ∀ x, Tendsto (fun n => f n x) l (𝓝 (v x))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x, Tendsto (fun n => f (φ n) x) atTop (𝓝 (v x)) := by
  obtain ⟨s,hc,hd⟩ := TopologicalSpace.exists_countable_dense X
  let _ : Countable s := hc.to_subtype
  have samples : Tendsto (fun n (x : s) => f n x) l (𝓝 (fun x : s => v x)) :=
    tendsto_pi_nhds.mpr fun x => lim x
  obtain ⟨φ,hm,hφ⟩ := (samples.mapClusterPt.mono hl).tendsto_subseq
  refine ⟨φ,hm,fun x => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨r,hr,near⟩ := equi x _ hp
  obtain ⟨y,hy,hys⟩ := Metric.dense_iff.mp hd x r hr
  have close : ∀ᶠ n in atTop, dist (f n y) (f n x) < ε / 3 :=
    near.mono fun _ hn => hn y (mem_ball.mp hy)
  have lv : dist (v y) (v x) ≤ ε / 3 :=
    le_of_tendsto ((lim y).dist (lim x)) ((close.filter_mono hl).mono fun _ h => h.le)
  have ly : Tendsto (fun n => f (φ n) y) atTop (𝓝 (v y)) :=
    tendsto_pi_nhds.mp hφ ⟨y,hys⟩
  filter_upwards [hm.tendsto_atTop.eventually close,Metric.tendsto_nhds.mp ly _ hp] with n h₁ h₂
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ (f (φ n) y) (v y) _).trans_lt (by linarith)

end Ricci5.Kummer.ChartCompactness

namespace Ricci5.Kummer.Schauder.SecondOrder

theorem OnBall.pointwise_subseq {o : E} {R α B : ℝ} {u : ℕ → E → E} {v : E → E}
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (ha : 0<α)
    (h : ∀ n, OnBall (u n) o R α B)
    (lim : ∀ x ∈ ball o R, Tendsto (fun n => u n x) l (𝓝 (v x))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x ∈ ball o R,
      Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x)) := by
  obtain ⟨φ,hm,H⟩ := (OnBall.open_bounds ha h).equi.subseq_of_filter
    (v:=fun x : ball o R => v x) hl (fun x => lim x x.property)
  exact ⟨φ,hm,fun x hx => H ⟨x,hx⟩⟩

end Ricci5.Kummer.Schauder.SecondOrder
