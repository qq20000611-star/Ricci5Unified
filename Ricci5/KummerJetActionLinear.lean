import Ricci5.KummerBianchiJets
import Ricci5.KummerJetGerm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Actual second jets are linear in the weighted input at interior
points of the fixed charts. At order zero the normalized row is the
rough Laplacian of the metric in those same coordinates. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance actionJet1 : NormedAddCommGroup FullJet := inferInstance
local instance actionJet2 : NormedSpace ℝ FullJet := inferInstance
local instance actionJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance actionJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

theorem fullJet_add_at {v w : E → E} {x : E}
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
    fullJet (v+w) x = fullJet v x + fullJet w x := by
  have h : fderiv ℝ (v+w) =ᶠ[𝓝 x] fderiv ℝ v + fderiv ℝ w := by
    filter_upwards [hv.eventually (by decide),hw.eventually (by decide)] with y hy hz
    exact fderiv_add (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  refine Prod.ext rfl (Prod.ext h.eq_of_nhds ?_)
  exact h.fderiv_eq.trans (fderiv_add
    ((hv.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
    ((hw.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)))

theorem fullJet_smul_at (c : ℝ) (v : E → E) (x : E) :
    fullJet (c • v) x = c • fullJet v x := by
  have h : fderiv ℝ (fderiv ℝ (c • v)) = c • fderiv ℝ (fderiv ℝ v) := by
    rw [fderiv_const_smul_field]
    exact fderiv_const_smul_field (𝕜:=ℝ) (f:=fderiv ℝ v) c
  unfold fullJet
  rw [h, fderiv_const_smul_field]
  rfl

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ b : ℝ}

set_option maxHeartbeats 1000000 in
theorem jet_action_linear (d : JetRows) (y : Resolved) (x : E)
    (hx : x ∈ ball (p y).center δ) (j : I) :
    ∃ L : WeightedC2 P p ν α δ →ₗ[ℝ] ℝ,
      ∀ u, L u = jetAction P p ν d (WeightedC2.toForm u) y x j := by
  let R : WeightedC2 P p ν α δ →ₗ[ℝ] (E → E) :=
    (patchReadLinear P (p y) ν).comp WeightedC2.toForm
  have sm (u : WeightedC2 P p ν α δ) : ContDiffAt ℝ 2 (R u) x := u.patch_regular y hx
  let L : WeightedC2 P p ν α δ →ₗ[ℝ] ℝ := {
    toFun u := d y j x (fullJet (R u) x)
    map_add' u v := by rw [map_add R, fullJet_add_at (sm u) (sm v), map_add]
    map_smul' c u := by rw [map_smul R, fullJet_smul_at, map_smul, RingHom.id_apply] }
  exact ⟨L, fun _ => rfl⟩

theorem areaPath_regular_at (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : b ∈ ball (1:ℝ) (1/2)) (y : Resolved) (x : E)
    (hx : x ∈ ball (p y).center δ) : RegularAt (areaPath P p b y) x := by
  constructor
  · filter_upwards [isOpen_ball.mem_nhds hx] with w hw
    exact radialMetric_pos_at sm (valid y) le hit hw
  · intro i j
    have err := area_error_smoothAt sm (valid y) le hit hx i j
    have entry : ContDiffAt ℝ (⊤ : ℕ∞) (areaEntry P (p y) i j) (b,x) := by
      simpa only [areaEntryError, Pi.add_def, sub_add_cancel] using
        err.add (contDiffAt_const (c:=(1:Square) i j))
    have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : E => (b,w)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    have res := entry.comp x d
    exact res.of_le (by simp)

set_option maxHeartbeats 1000000 in
theorem area_jet_zero (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : b ∈ ball (1:ℝ) (1/2)) (u : WeightedC2 P p ν α δ)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) (j : I) :
    roughCLM (areaProfile (b,areaLabel P (p y))) 1 j x
      (fullJet ((p y).read P ν (WeightedC2.toForm u)) x) =
      roughOne (areaPath P p b y) ((p y).read P ν (WeightedC2.toForm u)) x j := by
  have e : areaProfile (b,areaLabel P (p y)) =ᶠ[𝓝 x] areaPath P p b y :=
    (areaPath_eq sm valid le (ball_subset_closedBall hit) y).eventuallyEq_of_mem
      (isOpen_ball.mem_nhds hx)
  rw [roughCLM_germ e, roughCLM_apply (areaPath_regular_at sm valid le hit y x hx)
    (u.patch_regular y hx), one_mul]

end Ricci5.Kummer.RealGeometry

