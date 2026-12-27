import Ricci5.KummerAreaMixedSource
import Ricci5.KummerWeightedJetReading

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Mixed bounds for the area equation. The two scalar multipliers
are the normalization and the directional change of length. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
open LocalMetric.ShiftedSlice (roughOne)
local notation "∞" => (⊤ : ℕ∞)
set_option synthInstance.maxSize 8192
local instance ams1 : NormedAddCommGroup FullJet := inferInstance
local instance ams2 : NormedSpace ℝ FullJet := inferInstance
local instance ams3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance ams4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 4800000 in
theorem area_mixed_solution {α ν δ : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) (B : ℕ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k n : ℕ, ∀ D G : ℝ, 0 ≤ D → ∃ s C : ℝ,
      0 < s ∧ s < δ/2 ∧ 0 < C ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
        SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ y,
        ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X} {c f l : X → ℝ}
          {w : X → WeightedC2 P p ν α δ},
        c u ∈ ball (1:ℝ) (1/2) → ContDiffAt ℝ ∞ c u → ContDiffAt ℝ ∞ f u →
        ContDiffAt ℝ ∞ l u → ContDiffAt ℝ ∞ w u →
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i c u‖ ≤ D) →
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i f u‖ ≤ G) →
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i l u‖ ≤ D) →
        (∀ i, ‖iteratedFDeriv ℝ i w u‖ ≤ B i * P.a^(ν+1)) →
        (∀ᶠ v in 𝓝 u, ∀ x ∈ ball (p y).center δ,
          roughOne (areaPath P p (c v) y) (weightedRead y (w v)) x =
            (f v * l v) • bianchiRows P p ν (c v) y x) →
        Mixed (closedBall (p y).center s) α k u n
          (jetFamily (weightedRead y) w) (C * P.a^(ν+1)) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  obtain ⟨r,hr,get⟩ := area_mixed_source lo hi hd le ha hb
  refine ⟨min ε (min r capScaleThreshold),lt_min he (lt_min hr capScaleThreshold_pos),?_⟩
  intro k n D G dn
  have le' : δ ≤ 1/2 := by linarith
  obtain ⟨M,_,coeff⟩ := (box hd le).mixed_rows hd le' ha hb dn k n
  obtain ⟨J,_,src⟩ := get k n D dn
  obtain ⟨s,C,sp,ls,cp,gain⟩ := (box hd le).mixed_gain hd le' ha hb B
    (2^n*(G*(2^n*(D*J)))) M k n
  refine ⟨s,C,sp,ls,cp,?_⟩
  intro P p sm valid y X _ _ u c f l w hit hc hf hl hw bc bf bl bw eq
  have red {a : ℝ} (e : min ε (min r capScaleThreshold) ≤ a) : SmallScale P a :=
    ⟨sm.1.trans_le e,sm.2.1.trans_le e,sm.2.2.trans_le e⟩
  have cap := red ((min_le_right _ _).trans (min_le_right _ _))
  have mem := areaLabel_mem (red (min_le_left _ _)) (valid y)
  have a := coeff _ mem (ball_subset_closedBall hit) hc bc
  have g := gain (X:=X) (W:=WeightedC2 P p ν α δ) _ mem _ (ball_subset_closedBall hit) _ (Real.rpow_pos_of_pos P.ha (ν+1))
  rw [areaLabel_center] at a g
  refine g (weightedRead y) (weighted_jet_reading hd y) w u hw bw
    (fun j x v => roughCLM (areaProfile (c v,areaLabel P (p y))) 1 j x)
    (fun _ _ _ => rfl) a ?_
  intro j
  have source := src (red ((min_le_right _ _).trans (min_le_left _ _))) valid y hit hc bc j
  have product := (source.scalar hl bl).scalar hf bf
  simp only [mul_assoc] at product ⊢
  apply product.congr
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with z hz
  filter_upwards [eq,hc.continuousAt.eventually (isOpen_ball.mem_nhds hit)] with v ev hv
  change roughCLM (areaProfile (c v,areaLabel P (p y))) 1 j z (fullJet ((p y).read P ν (WeightedC2.toForm (w v))) z) = _
  rw [area_jet_zero cap valid le hv (w v) y z hz j]
  have e := congrFun (ev z hz) j
  simpa only [weightedRead,Pi.smul_apply,smul_eq_mul,mul_assoc] using e

end Ricci5.Kummer.RealGeometry
