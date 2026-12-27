import Ricci5.KummerAreaSpatialSolution
import Ricci5.KummerCutAdditiveShift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The direction derivative of the length and the prescribed-volume
factor combine to a single scalar on each chart. No spatial derivative
falls on that scalar. This yields a gain for the actual gauge equation. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice

set_option maxHeartbeats 2800000 in
theorem additive_spatial_gain {m ν α δ : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (B : ℝ) :
    ∃ r ρ s C : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < s ∧ s < δ/2 ∧ 0 < C ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ u ∈ ball (0 : Tip → ℝ) ρ,
      ∀ h : Tip → ℝ, ‖h‖ ≤ 1 → ∀ w : WeightedC2 P p ν α δ,
      AdditiveGaugeEquation m u h w → ‖w‖ ≤ B * P.a^(ν+1) → ∀ y,
      ContDiffOn ℝ 3 ((p y).read P ν (WeightedC2.toForm w)) (ball (p y).center s) ∧
      ∀ v : E, ‖v‖ ≤ 1 → ∀ q, q < s →
        OnBall (fun x => fderiv ℝ ((p y).read P ν (WeightedC2.toForm w)) x v)
          (p y).center q α (C * P.a^(ν+1)) := by
  obtain ⟨t,τ,D,G,_,ht,hτ,pos,jet⟩ := additive_data_smooth hm
  obtain ⟨a,σ,_,_,hp,hσ,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨r,s,C,hr,hs,lt,hc,gain⟩ := area_spatial_solution lo hi ha hb hd le B (G 0 * D 1)
  refine ⟨min (min t a) (min r capScaleThreshold),min τ σ,s,C,
    lt_min (lt_min ht hp) (lt_min hr capScaleThreshold_pos),lt_min hτ hσ,hs,lt,hc,?_⟩
  intro P p sm valid u hu h hh w eq hw y
  have red {e : ℝ} (l : min (min t a) (min r capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨sm.1.trans_le l,sm.2.1.trans_le l,sm.2.2.trans_le l⟩
  have cap := red ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ds,dc,_⟩ := jet P (red ((min_le_left _ _).trans (min_le_left _ _))) u
    (ball_subset_ball (min_le_left τ σ) hu)
  have hits := (inputs P (red ((min_le_left _ _).trans (min_le_right _ _))) u
    (ball_subset_ball (min_le_right τ σ) hu)).2.2.1
  let f := additiveFactor m P
  let l := additiveScales m P
  let d := fderiv ℝ l u h (tipAt y)
  have bf : |f u| ≤ G 0 := by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using dc.2 0
  have bl : ‖fderiv ℝ l u‖ ≤ D 1 := by simpa only [norm_iteratedFDeriv_one] using ds.2 1
  have bd : |d| ≤ D 1 :=
    (norm_le_pi_norm (fderiv ℝ l u h) (tipAt y)).trans
      (((fderiv ℝ l u).le_of_opNorm_le bl h).trans (mul_le_of_le_one_right (pos 1).1.le hh))
  have size : |f u * d| ≤ G 0 * D 1 := by
    rw [abs_mul]
    exact mul_le_mul bf bd (abs_nonneg _) (pos 0).2.1.le
  have init := ((w.norm_le_iff).mp hw).localBound y (δ/2) (half_lt_self hd)
  refine gain (red ((min_le_right _ _).trans (min_le_left _ _))) valid y _ (hits (tipAt y))
    (f u * d) size _ init ?_
  intro x hx
  have he := eq y x hx
  unfold additiveCharts scaledCharts TipBianchiRow at he
  rw [rough_smul_metric _ _ _ (additiveFactor_pos hm P u),
    inv_smul_eq_iff₀ (additiveFactor_pos hm P u).ne'] at he
  have rate := tip_bianchi_rate (ν:=ν) cap valid le hits (additiveFactor_pos hm P u)
    (dc.1.differentiableAt (by simp)) (ds.1.differentiableAt (by simp)) h y x hx
  rw [rate,smul_smul] at he
  exact he

end Ricci5.Kummer.RealGeometry
