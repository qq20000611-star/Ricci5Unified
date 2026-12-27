import Ricci5.KummerChartCompactness

/-! Compactness for coefficients that are only controlled on expanding chart
domains. Each neighborhood may start at its own index. The early terms may
even be discontinuous where a coordinate representative was extended by zero. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.ChartCompactness

variable {X V : Type*} [PseudoMetricSpace X] [MetricSpace V]

def TailEquicontinuous (f : ℕ → X → V) : Prop := ∀ x : X, ∀ ε : ℝ, 0<ε →
  ∃ r : ℝ, 0<r ∧ ∀ᶠ n in atTop, ∀ y : X, dist y x<r → dist (f n y) (f n x)<ε

def ConvergesAround (f : ℕ → X → V) (v : X → V) : Prop := ∀ x : X, ∀ ε : ℝ, 0<ε →
  ∃ r : ℝ, 0<r ∧ ∀ᶠ n in atTop, ∀ y : X, dist y x<r → dist (f n y) (v x)<ε

theorem TailEquicontinuous.subseq {f : ℕ → X → V} (h : TailEquicontinuous f)
    {φ : ℕ → ℕ} (hm : StrictMono φ) : TailEquicontinuous (f ∘ φ) := by
  intro x ε he
  obtain ⟨r,hr,H⟩:=h x ε he
  exact ⟨r,hr,hm.tendsto_atTop.eventually H⟩

theorem ConvergesAround.subseq {f : ℕ → X → V} {v : X → V} (h : ConvergesAround f v)
    {φ : ℕ → ℕ} (hm : StrictMono φ) : ConvergesAround (f ∘ φ) v := by
  intro x ε he
  obtain ⟨r,hr,H⟩:=h x ε he
  exact ⟨r,hr,hm.tendsto_atTop.eventually H⟩

theorem ConvergesAround.along {f : ℕ → X → V} {v : X → V} (h : ConvergesAround f v)
    {x : ℕ → X} {p : X} (hx : Tendsto x atTop (𝓝 p)) : Tendsto (fun n => f n (x n)) atTop (𝓝 (v p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r,hr,H⟩:=h p ε he
  filter_upwards [H,Metric.tendsto_nhds.mp hx r hr] with n hn near
  exact hn _ near

theorem ConvergesAround.pointwise {f : ℕ → X → V} {v : X → V} (h : ConvergesAround f v) (x : X) :
    Tendsto (fun n => f n x) atTop (𝓝 (v x)) := h.along (x:=fun _ => x) tendsto_const_nhds

theorem ConvergesAround.continuous {f : ℕ → X → V} {v : X → V} (h : ConvergesAround f v) :
    Continuous v := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  obtain ⟨r,hr,H⟩:=h x (ε/2) (half_pos he)
  refine ⟨r,hr,fun y hy => ?_⟩
  have lim := (h.pointwise y).dist (tendsto_const_nhds (x:=v x))
  exact (le_of_tendsto lim (H.mono fun n hn => (hn y hy).le)).trans_lt (half_lt_self he)

theorem ConvergesAround.locallyUniform {f : ℕ → X → V} {v : X → V} (h : ConvergesAround f v) :
    TendstoLocallyUniformly f v atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε he x
  obtain ⟨r,hr,H⟩:=h x (ε/2) (half_pos he)
  obtain ⟨d,hd,D⟩:=Metric.continuous_iff.mp h.continuous x (ε/2) (half_pos he)
  refine ⟨ball x (min r d),ball_mem_nhds _ (lt_min hr hd),?_⟩
  filter_upwards [H] with n hn y hy
  have hm:=lt_min_iff.mp (mem_ball.mp hy)
  have ht:=dist_triangle (v y) (v x) (f n y)
  have h₁:=D y hm.2
  have h₂:=hn y hm.1
  rw [dist_comm (v x)] at ht
  linarith

theorem convergesAround_of_pointwise {f : ℕ → X → V} {v : X → V} (he : TailEquicontinuous f)
    (hv : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (v x))) : ConvergesAround f v := by
  intro x ε hε
  obtain ⟨r,hr,H⟩:=he x (ε/2) (half_pos hε)
  refine ⟨r,hr,?_⟩
  filter_upwards [H,Metric.tendsto_nhds.mp (hv x) _ (half_pos hε)] with n hn near y hy
  exact (dist_triangle _ (f n x) _).trans_lt (by linarith [hn y hy])

section Extraction
variable {W : Type*} [NormedAddCommGroup W] [ProperSpace W]

theorem compact_samples (f : ℕ → ℕ → W)
    (hb : ∀ j, ∃ R : ℝ, ∀ᶠ n in atTop, ‖f n j‖≤R) :
    ∃ (φ : ℕ → ℕ) (v : ℕ → W), StrictMono φ ∧ ∀ j, Tendsto (fun n => f (φ n) j) atTop (𝓝 (v j)) := by
  classical
  have all (j : ℕ) : ∃ R : ℝ, ∀ n, ‖f n j‖≤R := by
    obtain ⟨R,H⟩:=hb j
    obtain ⟨N,hN⟩:=eventually_atTop.mp H
    refine ⟨max R (∑ i ∈ Finset.range N, ‖f i j‖),fun n => ?_⟩
    by_cases h : N≤n
    · exact (hN n h).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (f:=fun i => ‖f i j‖) (fun i _ => norm_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge h))).trans (le_max_right _ _)
  choose R B using all
  let K j:=closedBall (0:W) (R j)
  letI (j : ℕ) : CompactSpace (K j) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let v (n : ℕ) (j : ℕ) : K j := ⟨f n j,mem_closedBall_zero_iff.mpr (B j n)⟩
  obtain ⟨p,_,φ,hm,H⟩:=isCompact_univ.tendsto_subseq (fun n => mem_univ (v n))
  exact ⟨φ,fun j => (p j).val,hm,fun j => (continuous_subtype_val.tendsto _).comp ((continuous_apply j).continuousAt.tendsto.comp H)⟩

/-- A single subsequence works on the whole chart. No shared compact cutoff
or continuity of any globally extended field is assumed. -/
theorem extract_on_tails [SecondCountableTopology X] [Nonempty X] (f : ℕ → X → W)
    (hb : ∀ x, ∃ R : ℝ, ∀ᶠ n in atTop, ‖f n x‖≤R) (he : TailEquicontinuous f) :
    ∃ (φ : ℕ → ℕ) (v : X → W), StrictMono φ ∧ ConvergesAround (f ∘ φ) v ∧ Continuous v ∧
      TendstoLocallyUniformly (f ∘ φ) v atTop := by
  let d:=TopologicalSpace.denseSeq X
  obtain ⟨φ,b,hm,H⟩:=compact_samples (fun n j => f n (d j)) (fun j => hb (d j))
  have equi:=he.subseq hm
  have cx (x : X) : CauchySeq (fun n => f (φ n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hp : 0<ε/3 := by linarith
    obtain ⟨r,hr,near⟩:=equi x _ hp
    obtain ⟨j,hj⟩:=Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq X) x r hr
    have hd : dist (d j) x<r := by simpa only [d,dist_comm] using hj
    obtain ⟨N,hN⟩:=eventually_atTop.mp near
    obtain ⟨M,hM⟩:=Metric.cauchySeq_iff.mp (H j).cauchySeq (ε/3) hp
    refine ⟨max M N,fun n hn m hm' => ?_⟩
    have a:=hN n ((le_max_right _ _).trans hn) (d j) hd
    have b':=hN m ((le_max_right _ _).trans hm') (d j) hd
    have c:=hM n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm')
    change dist (f (φ n) (d j)) (f (φ n) x)<_ at a
    change dist (f (φ m) (d j)) (f (φ m) x)<_ at b'
    rw [dist_comm] at a
    exact (dist_triangle4 _ (f (φ n) (d j)) (f (φ m) (d j)) _).trans_lt (by linarith)
  choose v hv using fun x => cauchySeq_tendsto_of_complete (cx x)
  have conv:=convergesAround_of_pointwise equi hv
  exact ⟨φ,v,hm,conv,conv.continuous,conv.locallyUniform⟩

end Extraction
end Ricci5.Kummer.ChartCompactness
