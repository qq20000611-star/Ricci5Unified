import Ricci5.KummerOrbitExceptionalPeriodGram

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
open Metric


open private component_bound from Ricci5.KummerFramingEstimates

theorem gramPolynomial_smooth (i l : ModeIndex) : ContDiff ℝ ∞ (gramPolynomial i l) := by
  unfold gramPolynomial dotProduct
  fun_prop

theorem gramPolynomial_bound (B : ℝ) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (i l : ModeIndex) (v : Labels), ‖v‖ ≤ B →
      ‖iteratedFDeriv ℝ n (gramPolynomial i l) v‖ ≤ L := by
  have b (a : ModeIndex × ModeIndex) := (isCompact_closedBall (0:Labels) B).exists_bound_of_continuousOn
    ((gramPolynomial_smooth a.1 a.2).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞) ≤ ⊤))).continuousOn
  choose K hK using b
  refine ⟨∑ a, |K a|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro i l v hv
  exact ((hK (i,l) v (mem_closedBall_zero_iff.mpr hv)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f:=fun a => |K a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,l)))

def RealizesGram (a : ℝ) (p : Labels) (d : ℝ)
    (G : Labels → ModeIndex → ModeIndex → ℝ) : Prop :=
  ∀ v ∈ ball (0:Labels) d,
    ∃ (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple) (g : GaugeMetric)
      (X : Tip → Resolved → Two) (P Q : Tip → GlobalModeForm),
      M.GlobalModeData A u g X P Q ∧ M.PeriodModes A u P Q (relativePeriod a p v) ∧
      G v = M.halfTraceGram A u Q

theorem RealizesGram.germ {a d : ℝ} {p v : Labels} {G : Labels → ModeIndex → ModeIndex → ℝ}
    (g : RealizesGram a p d G) (hv : v ∈ ball (0:Labels) d) (i l : ModeIndex) :
    (fun w => G w i l - (if i = l then 1 else 0)) =ᶠ[𝓝 v]
      a^4 • (fun w => gramPolynomial i l (p+w)) := by
  filter_upwards [isOpen_ball.mem_nhds hv] with w hw
  obtain ⟨M,A,u,γ,X,P,Q,_,m,e⟩ := g w hw
  rw [e]
  exact m.factored i l

theorem uniform_trace_jets {C : ℝ} (hC : 0 < C) (d : ℝ) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (a : ℝ) (p : Labels), (∀ b, magnitude (p b) ≤ C) →
      ∀ G, RealizesGram a p d G → ∀ v ∈ ball (0:Labels) d, ∀ i l,
      ‖iteratedFDeriv ℝ n (fun w => G w i l - (if i = l then 1 else 0)) v‖ ≤ L * a^4 := by
  obtain ⟨L,lp,bd⟩ := gramPolynomial_bound (C+d) n
  refine ⟨L,lp,?_⟩
  intro a p hp G g v hv i l
  have pC : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr fun b =>
    (pi_norm_le_iff_of_nonneg hC.le).mpr fun j => by
      rw [Real.norm_eq_abs]
      exact (component_bound (p b) j).trans (hp b)
  have vd : ‖v‖ < d := mem_ball_zero_iff.mp hv
  have b := bd i l (p+v) ((norm_add_le _ _).trans (add_le_add pC vd.le))
  have sm : ContDiffAt ℝ n (fun w => gramPolynomial i l (p+w)) v :=
    ((gramPolynomial_smooth i l).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp v
      (contDiffAt_const.add contDiffAt_id)
  rw [((g.germ hv i l).iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_smul_apply sm,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ a^4),
    iteratedFDeriv_comp_add_left,mul_comm]
  exact mul_le_mul_of_nonneg_right b (by positivity)

theorem prescribed_trace_jets {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧
    (∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
      ∃ G, RealizesGram (R^8) p d G) ∧
    ∀ n : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels,
      (∀ b, magnitude (p b) ∈ Icc c C) → ∀ G, RealizesGram (R^8) p d G →
      ∀ v ∈ ball (0:Labels) d, ∀ i l,
      ‖iteratedFDeriv ℝ n (fun w => G w i l - (if i = l then 1 else 0)) v‖ ≤ L * (R^8)^4 := by
  obtain ⟨d,r,K,L,H,_,hd,hr,_,_,fam⟩ := prescribed_period_modes hc hC
  refine ⟨d,r,hd,hr,?_,?_⟩
  · intro R hR p band
    obtain ⟨s,N,B,_,info⟩ := fam R hR p band
    refine ⟨fun v i l => (if i = l then 1 else 0) +
      gramPolynomial i l (relativePeriod (R^8) p v),?_⟩
    intro v hv
    obtain ⟨_,_,_,_,_,_,T,_,_,_,_,_,_,_,_,_,_,_,⟨X,P,Q,dg,m⟩,_⟩ := info v hv
    refine ⟨N v,_,_,_,X,P,Q,dg,m,?_⟩
    funext i l
    exact (m.entries i l).symm
  · intro n
    obtain ⟨B,bp,b⟩ := uniform_trace_jets hC d n
    exact ⟨B,bp,fun R _ p hp => b (R^8) p (fun i => (hp i).2)⟩

end Ricci5.Kummer.Forms.IndependentMarking
