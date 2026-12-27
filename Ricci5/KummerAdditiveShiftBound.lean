import Ricci5.KummerTipShiftBound
import Ricci5.KummerAdditiveRaiseEq
import Ricci5.KummerTipDirection
import Ricci5.KummerAdditiveData

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All mixed derivatives of the genuine raised vector, including
the derivative of the inverse common volume factor. The product is
formed before evaluation so that no chart-dependent constant enters. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


set_option maxHeartbeats 3200000 in
theorem additive_shift_bound {m ν α δ : ℝ} (hm : 0 < m) (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (C : ℕ → ℝ) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {w : (Tip → ℝ) → WeightedC2 P p ν α δ} {u : Tip → ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → u ∈ ball (0:Tip → ℝ) ρ →
      ContDiffAt ℝ (⊤ : ℕ∞) w u →
      (∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * P.a^(ν+1)) →
      ∀ n, ∀ d : Fin n → (Tip → ℝ), (∀ k, ‖d k‖ ≤ 1) → ∀ y s, 0 < s → s < δ →
        OnBall (fun x => iteratedFDeriv ℝ n (fun v => additiveShift m v (w v) y x) u d)
          (p y).center s α (D n * (P.a/radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,ρ,D,_,H,hr,hρ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨s,σ,_,_,hs,hσ,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨t,B,ht,hB,get⟩ := tip_shift_bound lo ha hb hd le D (frechetSmulCost H C)
  refine ⟨min (min r s) (min t capScaleThreshold),min ρ σ,B,
    lt_min (lt_min hr hs) (lt_min ht capScaleThreshold_pos),lt_min hρ hσ,hB,?_⟩
  intro P p w u sm valid hit hw bw n d unit y a ha' sub
  have red {e : ℝ} (he : min (min r s) (min t capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨sm.1.trans_le he,sm.2.1.trans_le he,sm.2.2.trans_le he⟩
  obtain ⟨scale,_,inv⟩ := jet P (red ((min_le_left _ _).trans (min_le_left _ _))) u
    (ball_subset_ball (min_le_left ρ σ) hit)
  have inp := inputs P (red ((min_le_left _ _).trans (min_le_right _ _)))
  have sc := red ((min_le_right _ _).trans (min_le_right _ _))
  have hit' := ball_subset_ball (min_le_right ρ σ) hit
  obtain ⟨hp,_,bp⟩ := tip_direction_bounds (h:=0) scale.1 scale.2 (by simp) (tipAt y)
  have nn := Real.rpow_nonneg P.ha.le (ν+1)
  have est := small_smul_bound inv.1 hw nn inv.2 bw
  have aux := get (red ((min_le_right _ _).trans (min_le_left _ _))) valid
    ((inp u hit').2.2.1 (tipAt y)) hp (fun k => (bp k).1) (inv.1.smul hw) est n d unit y a ha' sub
  apply aux.of_germs
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball sub hx)] with z hz
  have eq : (fun v => additiveShift m v (w v) y z) =ᶠ[𝓝 u] fun v =>
      rawRaise P p y z (additiveScales m P v (tipAt y))
        (chartGauge ((additiveFactor m P v)⁻¹ • w v) y z) := by
    filter_upwards [isOpen_ball.mem_nhds hit'] with v hv
    exact additive_raise_eq hm sc valid le (inp v hv).2.2.1 (w v) y z hz
  exact congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n => Tip → ℝ) E => L d)
    ((eq.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds)

end Ricci5.Kummer.RealGeometry
