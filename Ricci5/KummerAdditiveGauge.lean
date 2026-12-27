import Ricci5.KummerAdditiveSmoothIso
import Ricci5.KummerAdditiveForcing
import Ricci5.KummerSmallApplication

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All mixed derivatives of the Bianchi correction for any direction
in the unit ball of independent additive areas. Chart families, operator
spaces, volume, area increments and the actual equation are simultaneous. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open MeasureTheory DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem AdditiveChartLaw.mono {m δ ρ τ : ℝ} {hm : 0 < m} {P : BackgroundScale}
    {p : Resolved → SchauderPatch} (chart : AdditiveChartLaw hm P p δ ρ)
    (le : τ ≤ ρ) : AdditiveChartLaw hm P p δ τ := by
  intro y x hx
  obtain ⟨F,e,law⟩ := chart y x hx
  refine ⟨F,e,?_⟩
  filter_upwards [law] with z hz
  exact ⟨hz.1,fun u hu => hz.2 u (ball_subset_ball le hu)⟩

set_option maxHeartbeats 4200000 in
theorem cut_additive_gauge {m ν α : ℝ} (hm : 0 < m)
    (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ (r δ ρ : ℝ) (M N C D : ℕ → ℝ),
      0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧
      (∀ n, 0 < M n ∧ 0 < N n ∧ 0 < C n ∧ 0 < D n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      AdditiveChartLaw hm P p δ ρ ∧
      ∃ (A : (Tip → ℝ) → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α)
        (T : (Tip → ℝ) → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ),
        ContDiffOn ℝ (⊤ : ℕ∞) A (ball (0:Tip → ℝ) ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) T (ball (0:Tip → ℝ) ρ) ∧
        (∀ u ∈ ball (0:Tip → ℝ) ρ,
          (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved)
            (additiveMetric hm P u)) = m ∧
          (∀ b side, markedArea (additiveMetric hm P u) b side =
            markedArea (additiveMetric hm P 0) b side + P.a^2 * u b) ∧
          (∀ side, HasFDerivAt (additivePeriods hm P side)
            (P.a^2 • ContinuousLinearMap.id ℝ (Tip → ℝ)) u) ∧
          (∀ f w, MetricEquation (additiveCharts m P p u) w f ↔ A u w = f) ∧
          (∀ f w, A u w = f ↔ w = T u f) ∧
          ∀ n, ‖iteratedFDeriv ℝ n A u‖ ≤ M n ∧ ‖iteratedFDeriv ℝ n T u‖ ≤ N n) ∧
        ∀ h : Tip → ℝ, ‖h‖ ≤ 1 →
        ∃ (f : (Tip → ℝ) → TestSource P ν α) (w : (Tip → ℝ) → WeightedC2 P p ν α δ),
          ContDiffOn ℝ (⊤ : ℕ∞) f (ball (0:Tip → ℝ) ρ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0:Tip → ℝ) ρ) ∧
          ∀ u ∈ ball (0:Tip → ℝ) ρ,
            (∀ y, ∀ x ∈ ball (p y).center δ,
              (p y).read P (ν+2) (TestSource.toForm (f u)) x =
                TipBianchiRow P p ν (additiveFactor m P) (additiveScales m P) u h y x) ∧
            w u = T u (f u) ∧
            (∀ v, AdditiveGaugeEquation m u h v ↔ v = w u) ∧
            ∀ n, ‖iteratedFDeriv ℝ n f u‖ ≤ C n * P.a^(ν+1) ∧
              ‖iteratedFDeriv ℝ n w u‖ ≤ D n * P.a^(ν+1) := by
  obtain ⟨r,δ,ρ,M,N,hr,hd,le,hρ,pos,get⟩ := cut_additive_smooth_isomorphism hm lo hi ha hb
  obtain ⟨s,σ,C,hs,hσ,hC,source⟩ := additive_forcing hm lo hi hd le ha hb
  obtain ⟨t,ht,small⟩ := Variational.eighth_radius_data hs
  let D := frechetSmulCost N C
  refine ⟨min r t,δ,min ρ σ,M,N,C,fun n => |D n|+1,lt_min hr ht,hd,le,lt_min hρ hσ,
    fun n => ⟨(pos n).1,(pos n).2,hC n,by positivity⟩,?_⟩
  intro R hit
  obtain ⟨P,pa,S,p,valid,chart,A,T,sa,st,spec⟩ := get R
    ⟨hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have sm := (small R ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩ P pa S).2.1
  let U := ball (0:Tip → ℝ) (min ρ σ)
  have sub : U ⊆ ball (0:Tip → ℝ) ρ := ball_subset_ball (min_le_left _ _)
  refine ⟨P,pa,S,p,valid,chart.mono (min_le_left _ _),A,T,sa.mono sub,st.mono sub,
    fun u hu => spec u (sub hu),?_⟩
  intro h hh
  obtain ⟨f,bound⟩ := source sm valid h hh
  have sub' : U ⊆ ball (0:Tip → ℝ) σ := ball_subset_ball (min_le_right _ _)
  have sf : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    fun u hu => (bound u (sub' hu)).1.contDiffWithinAt
  refine ⟨f,fun u => T u (f u),sf,(st.mono sub).clm_apply sf,?_⟩
  intro u hu
  obtain ⟨df,bf,read,gauge⟩ := bound u (sub' hu)
  obtain ⟨_,_,_,eq,inv,est⟩ := spec u (sub hu)
  refine ⟨read,rfl,fun v => (gauge v).trans ((eq _ _).trans (inv _ _)),fun n => ⟨bf n,?_⟩⟩
  have nn := Real.rpow_nonneg P.ha.le (ν+1)
  have et (k) := (est k).2
  exact (small_apply_bound nn (st.contDiffAt (isOpen_ball.mem_nhds (sub hu))) df et bf n).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self (D n)).trans (le_add_of_nonneg_right zero_le_one)) nn)

end Ricci5.Kummer.RealGeometry
