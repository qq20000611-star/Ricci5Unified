import Ricci5.KummerOrbitQuatOrientation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
open scoped Matrix.Norms.Operator

theorem normalizer_margin (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, ‖p‖ ≤ C →
      ‖normalizer (R^8) p - 1‖ < δ := by
  let P := fun x : ℝ × Labels => ‖normalizer (x.1^8) x.2 - 1‖ < δ
  have h (q : Labels) : ∀ᶠ x in 𝓝 ((0:ℝ),q), P x := by
    have ct : Continuous (fun x : ℝ × Labels => (-((x.1^8)^4)) • scatter x.2) :=
      (((continuous_fst.pow 8).pow 4).neg).smul (scatter_smooth.continuous.comp continuous_snd)
    have t : Tendsto (fun x : ℝ × Labels => (-((x.1^8)^4)) • scatter x.2)
        (𝓝 ((0:ℝ),q)) (𝓝 0) := by simpa using ct.tendsto (0,q)
    have f : Tendsto PeriodChart.frame (𝓝 0) (𝓝 1) := by
      simpa using frame_smooth.continuousAt.tendsto
    filter_upwards [(f.comp t).eventually (ball_mem_nhds _ hd)] with x hx
    change ‖normalizer (x.1^8) x.2 - 1‖ < δ
    rw [←dist_eq_norm];exact hx
  obtain ⟨r,rp,hr⟩ := uniform_tube C h
  exact ⟨r,rp,fun R hR => hr R (by rw [abs_of_pos hR.1];exact hR.2.le)⟩

theorem orientation_threshold (C K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, ‖p‖ ≤ C →
    ∀ (M : IndependentMarking) {b : Labels} {s : Tip → Bool}, M.Realizes b s → M.densityClose →
    ∀ {q D H : ℝ} {u : ℕ → SmoothPotentialTriple},
      (∀ n, M.WeightedEnergyBall (R^8) K (u n)) →
      M.PointwiseSolution (normalizer (R^8) p) (R^8) K q D H u →
      ∀ y, M.limitSign (normalizer (R^8) p) u y = 1 := by
  by_cases ne : Nonempty IndependentMarking
  case neg => exact ⟨1,one_pos,fun _ _ _ _ M => (ne ⟨M⟩).elim⟩
  obtain ⟨N⟩ := ne
  obtain ⟨δ,dp,margin⟩ := orientation_margin N
  obtain ⟨G,gp,bd⟩ := window_limit_bound N
  obtain ⟨r,rp,close⟩ := normalizer_margin C dp
  have ct : Continuous (fun R : ℝ => gain (R^8)) :=
    (continuous_id.pow 8).rpow_const (fun _ => Or.inr (by norm_num))
  have sm : ∀ᶠ R in 𝓝 (0:ℝ), G * (K * gain (R^8))^2 < δ^2 :=
    (continuous_const.mul ((continuous_const.mul ct).pow 2)).continuousAt.eventually_lt
      continuousAt_const (by norm_num [gain];positivity)
  obtain ⟨ρ,ρp,fit⟩ := Metric.mem_nhds_iff.mp sm
  obtain ⟨w,inst,v,hv⟩ := exterior_test_point
  refine ⟨min r ρ,lt_min rp ρp,?_⟩
  intro R hR p hp M b s h det q D H u stay sol y
  let F := (ChartIndex.window w).atParam v
  let A := normalizer (R^8) p
  have hf : (ChartIndex.window w).param v ∈ F.index.active M.atlas.S := fixed_active M hv
  have low := bd M h det w v hv (pow_pos hR.1 8) stay (sol.convergence F)
  have up : G * (K * gain (R^8))^2 < δ^2 := fit (show R ∈ ball (0:ℝ) ρ by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos hR.1];exact (lt_min_iff.mp hR.2).2)
  have small : ‖orbitLimit u F‖ < δ := lt_of_pow_lt_pow_left₀ 2 dp.le (low.trans_lt up)
  have good := margin A _ (close R ⟨hR.1,(lt_min_iff.mp hR.2).1⟩ p hp) small
  have eq : M.limitTriple A u F = N.windowSeed A + orbitLimit u F := by
    funext j
    rw [Pi.add_apply,windowSeed_eq N M w v.val]
    rfl
  rw [sol.sign_local.apply_eq_of_preconnectedSpace y ((ChartIndex.window w).param v),
    ←sol.sign_frame F hf]
  exact orientation_sign (sol.unit F hf) (eq.symm ▸ good)

end Ricci5.Kummer.Forms.IndependentMarking
