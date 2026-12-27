import Ricci5.EguchiHansonBochnerMetric
import Ricci5.EguchiHansonMaximum

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The maximum argument for locally smooth approximations. The two affine
approximating families need only converge chart by chart. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric Wirtinger

theorem lap_continuous {a : ℝ} (ha : 0<a) {f : C2 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (lap a f) := by
  let F := pack (fun y => (f y : ℂ)) (Complex.ofRealCLM.contDiff.comp hf)
  have eq (x : C2) : lap a f x = 8*((trace (inverse a ha) F).val x).re := lap_trace ha F x
  simp_rw [funext eq]
  exact continuous_const.mul (Complex.continuous_re.comp (smooth _).continuous)

private def penalty (p x : C2) : ℝ :=
  Complex.normSq (x.1-p.1) + Complex.normSq (x.2-p.2)

private theorem penalty_smooth (p : C2) : ContDiff ℝ (⊤ : ℕ∞) (penalty p) :=
  (normSq_smooth.comp (contDiff_fst.sub contDiff_const)).add
    (normSq_smooth.comp (contDiff_snd.sub contDiff_const))

private theorem penalty_eq_zero {p x : C2} (h : penalty p x ≤ 0) : x = p := by
  have h₁ := Complex.normSq_nonneg (x.1-p.1)
  have h₂ := Complex.normSq_nonneg (x.2-p.2)
  unfold penalty at h
  exact Prod.ext (sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith)))
    (sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith)))

private theorem barrier_smooth : ContDiff ℝ (⊤ : ℕ∞) fibreSquare :=
  (normSq_smooth.comp contDiff_snd).mul ((weight_smooth.comp contDiff_fst).pow 2)

private theorem degree_two {f : C2 → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ 2 f := hs.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))

/-- If the negative part of the Laplacians disappears along every converging
sequence, a chart limit cannot have an interior maximum after addition of
any positive multiple of the EH exhaustion. -/
theorem no_barrier_max_of_approx {a : ℝ} (ha : 0<a) {f : C2 → ℝ} {u : ℕ → C2 → ℝ}
    (hu : ∀ n, ContDiff ℝ 2 (u n))
    (hv : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → C2) (q : C2), Tendsto x atTop (𝓝 q) →
      Tendsto (fun n => u (φ n) (x n)) atTop (𝓝 (f q)))
    (hlower : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → C2) (q : C2), Tendsto x atTop (𝓝 q) →
      ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, -ε ≤ lap a (u (φ n)) (x n))
    (p : C2) (η : ℝ) (hη : 0<η) : ¬IsLocalMax (fun y => f y+η*fibreSquare y) p := by
  intro hm
  let A := η * lap a fibreSquare p
  let D := lap a (penalty p) p
  let c := A/(2*(|D|+1))
  have hA : 0<A := mul_pos hη (lap_fibreSquare_pos ha p)
  have hden : 0<2*(|D|+1) := by positivity
  have hc : 0<c := div_pos hA hden
  have heq : c*(2*(|D|+1))=A := div_mul_cancel₀ _ hden.ne'
  let b := fun x : C2 => η*fibreSquare x + (-c)*penalty p x
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun x : C2 => η*fibreSquare x) := contDiff_const.mul barrier_smooth
  have hb : ContDiff ℝ (⊤ : ℕ∞) b := hbase.add (contDiff_const.mul (penalty_smooth p))
  have hbaseLap : lap a (fun x : C2 => η*fibreSquare x) p = A := by
    have he := lap_add_barrier (f := fun _ : C2 => (0:ℝ)) contDiff_const η a p
    simpa [A,lap,lineLevi] using he
  have hpos : 0 < lap a b p := by
    rw [show lap a b p = _ from lap_add_scaled (degree_two hbase) (degree_two (penalty_smooth p)) (-c) a p,
      hbaseLap]
    change 0<A+(-c)*D
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr (le_abs_self D)), mul_nonneg hc.le (abs_nonneg D)]
  obtain ⟨r,hr,hnear⟩ := Metric.mem_nhds_iff.mp hm
  let S := closedBall p (r/2)
  have hsub : S ⊆ ball p r := closedBall_subset_ball (half_lt_self hr)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hpS : p∈S := mem_closedBall_self (half_pos hr).le
  have maxExists (n : ℕ) := hS.exists_isMaxOn ⟨p,hpS⟩ ((hu n).continuous.add hb.continuous).continuousOn
  choose y hy hmax using maxExists
  obtain ⟨q,hq,φ,hφ,H⟩ := hS.tendsto_subseq hy
  have limitmax : f p+b p ≤ f q+b q := le_of_tendsto_of_tendsto
    ((hv φ hφ _ p tendsto_const_nhds).add tendsto_const_nhds)
    ((hv φ hφ _ q H).add (hb.continuous.continuousAt.tendsto.comp H))
    (.of_forall (fun n => hmax (φ n) hpS))
  have atq := hnear (hsub hq)
  change f q+η*fibreSquare q ≤ f p+η*fibreSquare p at atq
  have hpp : penalty p p=0 := by simp [penalty]
  change f p+(η*fibreSquare p+(-c)*penalty p p)≤f q+(η*fibreSquare q+(-c)*penalty p q) at limitmax
  rw [hpp] at limitmax
  have eq : q=p := by
    apply penalty_eq_zero
    by_contra! hqt
    nlinarith [mul_pos hc hqt]
  subst q
  have interior := H.eventually (Metric.ball_mem_nhds p (half_pos hr))
  have Hlap := (lap_continuous ha hb).continuousAt.tendsto.comp H
  let ε := lap a b p/2
  have hε : 0<ε := half_pos hpos
  have above := Hlap.eventually (Ioi_mem_nhds (half_lt_self hpos))
  have lower := hlower φ hφ _ p H ε hε
  obtain ⟨n,hn,hi,hl⟩ := (above.and (interior.and lower)).exists
  have hloc : IsLocalMax (fun z => u (φ n) z+b z) (y (φ n)) := by
    filter_upwards [isOpen_ball.mem_nhds hi] with z hz
    exact hmax (φ n) (ball_subset_closedBall hz)
  have nonpos := lap_nonpos_at_max ha ((hu _).continuous.add hb.continuous).continuousAt hloc
  have addLap := lap_add_scaled (hu (φ n)) (degree_two hb) 1 a (y (φ n))
  simp only [one_mul] at addLap
  change lap a (fun z => u (φ n) z+b z) (y (φ n))≤0 at nonpos
  rw [addLap] at nonpos
  change ε < lap a b (y (φ n)) at hn
  change -ε ≤ lap a (u (φ n)) (y (φ n)) at hl
  linarith

/-- A decaying compatible limit of locally approximately subharmonic
smooth families is nonpositive on both entire EH charts. -/
theorem nonpos_of_chart_approximations {a : ℝ} (ha : 0<a) {f : Bool → C2 → ℝ}
    {u : ℕ → Bool → C2 → ℝ} (hf : ∀ i, Continuous (f i)) (hg : Compatible f)
    (hu : ∀ n i, ContDiff ℝ 2 (u n i))
    (hv : ∀ i (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → C2) (q : C2), Tendsto x atTop (𝓝 q) →
      Tendsto (fun n => u (φ n) i (x n)) atTop (𝓝 (f i q)))
    (hΔ : ∀ i (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → C2) (q : C2), Tendsto x atTop (𝓝 q) →
      ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, -ε ≤ lap a (u (φ n) i) (x n))
    (hinfty : ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ i p, R≤fibreSquare p → f i p≤ε) :
    ∀ i p, f i p≤0 :=
  nonpos_of_no_barrier_max hf hg hinfty (fun i => no_barrier_max_of_approx ha
    (fun n => hu n i) (hv i) (hΔ i))

end Ricci5.Kummer.EHMaximum
