import Ricci5.KummerCutAdditiveShift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pointwise parameter regularity for the fields in the actual charts.
We keep the normalisation inside the shift and the full metric rate
inside the horizontal component. No parameter regularity of solutions
of a different equation is used. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

variable {m ν α δ : ℝ}

set_option maxHeartbeats 2400000 in
theorem additive_shift_smooth (hm : 0 < m) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {w : (Tip → ℝ) → WeightedC2 P p ν α δ} {u : Tip → ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → u ∈ ball (0:Tip → ℝ) ρ →
      ContDiffAt ℝ (⊤ : ℕ∞) w u → ∀ y, ∀ x ∈ ball (p y).center δ,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun v => additiveShift m v (w v) y x) u := by
  obtain ⟨r,ρ,_,_,_,hr,hρ,_,jet⟩ := additive_data_smooth hm
  obtain ⟨s,σ,_,_,hs,hσ,_,_,inputs⟩ := additive_inputs hm one_pos
  obtain ⟨t,_,ht,_,get⟩ := raw_raise_bound ha hb hd le
  refine ⟨min (min r s) (min t capScaleThreshold),min ρ σ,
    lt_min (lt_min hr hs) (lt_min ht capScaleThreshold_pos),lt_min hρ hσ,?_⟩
  intro P p w u sm valid hit hw y x hx
  have red {e : ℝ} (he : min (min r s) (min t capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨sm.1.trans_le he,sm.2.1.trans_le he,sm.2.2.trans_le he⟩
  obtain ⟨scale,_,inv⟩ := jet P (red ((min_le_left _ _).trans (min_le_left _ _))) u
    (ball_subset_ball (min_le_left ρ σ) hit)
  have inp := inputs P (red ((min_le_left _ _).trans (min_le_right _ _)))
  have sc := red ((min_le_right _ _).trans (min_le_right _ _))
  have hu := ball_subset_ball (min_le_right ρ σ) hit
  have hp := (tip_direction_bounds (h:=0) scale.1 scale.2 (by simp) (tipAt y)).1
  have reg := (get (red ((min_le_right _ _).trans (min_le_left _ _))) valid _
    ((inp u hu).2.2.1 (tipAt y)) y).1 x hx
  have read := (chartGaugeCLM P (p:=p) ν α y hx).contDiff.contDiffAt.comp u (inv.1.smul hw)
  apply ((reg.comp u hp).clm_apply read).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  exact additive_raise_eq hm sc valid le (inp v hv).2.2.1 (w v) y x hx

set_option maxHeartbeats 2900000 in
theorem additive_horizontal_smooth (hm : 0 < m) (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (C : ℕ → ℝ) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {w : (Tip → ℝ) → WeightedC2 P p ν α δ} {u : Tip → ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → u ∈ ball (0:Tip → ℝ) ρ →
      ContDiffAt ℝ (⊤ : ℕ∞) w u →
      (∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * P.a^(ν+1)) →
      ∀ h : Tip → ℝ, ∀ y, ∀ x ∈ closedBall (p y).center (δ/2), ∀ i j : I,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun v => additiveHorizontal m v h (w v) y x i j) u := by
  obtain ⟨r,ρ,_,hr,hρ,grad⟩ := multi_covariant_box hm lo ha hb hd le C
  obtain ⟨s,σ,_,hs,hσ,_,smooth⟩ := additive_chart_decay hm hd le
  obtain ⟨t,τ,_,_,ht,hτ,_,_,inputs⟩ := additive_inputs hm one_pos
  refine ⟨min (min r s) (min t capScaleThreshold),min (min ρ σ) τ,
    lt_min (lt_min hr hs) (lt_min ht capScaleThreshold_pos),lt_min (lt_min hρ hσ) hτ,?_⟩
  intro P p w u sm valid hit hw bw h y x hx i j
  have red {e : ℝ} (he : min (min r s) (min t capScaleThreshold) ≤ e) : SmallScale P e :=
    ⟨sm.1.trans_le he,sm.2.1.trans_le he,sm.2.2.trans_le he⟩
  have sub {a : ℝ} (e : min (min ρ σ) τ ≤ a) := ball_subset_ball e hit
  have g := grad (red ((min_le_left _ _).trans (min_le_left _ _))) valid
    (sub ((min_le_left _ _).trans (min_le_left _ _))) hw bw y
  have inside := closedBall_subset_ball (half_lt_self hd) hx
  have cf := (smooth (red ((min_le_left _ _).trans (min_le_right _ _))) valid u
    (sub ((min_le_left _ _).trans (min_le_right _ _))) y i j x inside).1
  have df : ContDiffAt ℝ (⊤ : ℕ∞) (fun v =>
      tipMetricRate P p (additiveFactor m P) (additiveScales m P) v h y x i j) u :=
    (cf.fderiv_right (by simp)).clm_apply contDiffAt_const
  apply (df.sub (((g i j).1 x hx).add ((g j i).1 x hx))).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (sub (min_le_right _ _))] with v hv
  have sc := red ((min_le_right _ _).trans (min_le_right _ _))
  have inp := inputs P (red ((min_le_right _ _).trans (min_le_left _ _))) v hv
  exact additive_horizontal_components hm sc valid le inp.2.2.1 h (w v) y x inside i j

end Ricci5.Kummer.RealGeometry
