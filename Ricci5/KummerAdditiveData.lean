import Ricci5.KummerMassUniform
import Ricci5.KummerAdditiveInputs

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Identify the auxiliary compact family with the actual volume
compensation and all sixteen cap scales, including the dependence on
the area adjustment at every other tip. -/
noncomputable section
open Metric Set Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Concentration

theorem MassJetBound.congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Tip → ℝ) → F} {u : Tip → ℝ} {D : ℕ → ℝ}
    (h : MassJetBound f u D) (eq : g =ᶠ[𝓝 u] f) : MassJetBound g u D := by
  refine ⟨h.1.congr_of_eventuallyEq eq,fun n => ?_⟩
  rw [(eq.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
  exact h.2 n

theorem additive_data_eq (m : ℝ) {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : areaInput m P u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    additiveScales m P u = massScales ((initialFactor m P,massWeights P),u) ∧
    additiveFactor m P u = massFactor ((initialFactor m P,massWeights P),u) := by
  have e : massRoot ((initialFactor m P,massWeights P),u) = balanceRoot P (areaInput m P u) := by
    rw [massRoot,massRad_eq]
    rfl
  constructor
  · funext b
    rw [massScales,e]
    change Real.sqrt (1 + ((Real.pi + areaInput m P u b) / balanceRoot P (areaInput m P u)
      - Real.pi) / Real.pi) = Real.sqrt ((1 + areaInput m P u b / Real.pi) /
        balanceRoot P (areaInput m P u))
    congr 1
    have hp := Real.pi_ne_zero
    have hb := (balanceRoot_pos P hu).ne'
    field_simp
    ring
  · rw [massFactor,e]
    exact balanced_factor m sm hu

set_option maxHeartbeats 1800000 in
theorem additive_data_smooth {m : ℝ} (hm : 0 < m) :
    ∃ (r ρ : ℝ) (D G H : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧
      (∀ n, 0 < D n ∧ 0 < G n ∧ 0 < H n) ∧
      ∀ P : BackgroundScale, SmallScale P r → ∀ u ∈ ball (0:Tip → ℝ) ρ,
      MassJetBound (additiveScales m P) u D ∧
      MassJetBound (additiveFactor m P) u G ∧
      MassJetBound (fun v => (additiveFactor m P v)⁻¹) u H := by
  obtain ⟨r,c,C,hr,hc,_,get⟩ := initial_uniform_bounds hm
  obtain ⟨D,G,H,hpos,jet⟩ := mass_uniform_bounds (C:=C) hc
  refine ⟨min r capScaleThreshold,c*(Real.pi/8),D,G,H,lt_min hr capScaleThreshold_pos,
    by positivity,hpos,?_⟩
  intro P small u hu
  have red {a : ℝ} (h : min r capScaleThreshold ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have bounds := get P (red (min_le_left _ _))
  obtain ⟨d,g,j⟩ := jet _ bounds _ (massWeights_mem P) _ (ball_subset_closedBall hu)
  have hit (v) (hv : v ∈ ball (0:Tip → ℝ) (c*(Real.pi/8))) :=
    additive_data_eq m (red (min_le_right _ _)) (areaInput_mem hm
      (ball_subset_closedBall (ball_subset_ball
        (mul_le_mul_of_nonneg_right bounds.1 (by positivity)) hv)))
  refine ⟨d.congr ?_,g.congr ?_,j.congr ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hu] with v hv using (hit v hv).1
  · filter_upwards [isOpen_ball.mem_nhds hu] with v hv using (hit v hv).2
  · filter_upwards [isOpen_ball.mem_nhds hu] with v hv using congrArg Inv.inv (hit v hv).2

end Ricci5.Kummer.RealGeometry
