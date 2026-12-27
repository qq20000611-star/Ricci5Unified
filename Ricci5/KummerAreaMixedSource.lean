import Ricci5.KummerMixedRows
import Ricci5.KummerAreaHigherSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual weighted Bianchi source composed with a scalar path in
parameter space. Its mixed estimates are homogeneous in the weight. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
local notation "∞" => (⊤ : ℕ∞)

theorem bianchi_iterated {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {δ : ℝ} (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (ν : ℝ) (y : Resolved) {x : E} (hx : x ∈ ball (p y).center δ) (j : I)
    (n : ℕ) (b : ℝ) (hb : b ∈ ball (1:ℝ) (1/2)) :
    iteratedDeriv n (fun t => bianchiRows P p ν t y x j) b =
      bianchiJetRows P p ν n b y x j := by
  induction n generalizing b with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have e : iteratedDeriv n (fun t => bianchiRows P p ν t y x j) =ᶠ[𝓝 b]
        (fun t => bianchiJetRows P p ν n t y x j) := by
      filter_upwards [isOpen_ball.mem_nhds hb] with z hz
      exact ih z hz
    rw [iteratedDeriv_succ,e.deriv_eq]
    exact (bianchiJetRows_deriv sm valid le ν n b hb y x hx j).deriv

set_option maxHeartbeats 2600000 in
theorem area_mixed_source {α ν δ : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ k n : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ D : ℝ, 0 < D ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
        SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ y,
        ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X} {c : X → ℝ},
        c u ∈ ball (1:ℝ) (1/2) → ContDiffAt ℝ ∞ c u →
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i c u‖ ≤ B) → ∀ j,
        Mixed (closedBall (p y).center (δ/2)) α k u n
          (fun x v => bianchiRows P p ν (c v) y x j) (D * P.a^(ν+1)) := by
  obtain ⟨r,hr,src⟩ := area_higher_source lo hi hd le ha hb
  refine ⟨min r capScaleThreshold,lt_min hr capScaleThreshold_pos,?_⟩
  intro k n B bn
  choose D pos get using fun i : ℕ => src k (List.replicate i none)
  obtain ⟨M,mp,up⟩ := finite_order_majorant D n
  refine ⟨compCost B n*M,mul_pos (compCost_pos bn n) mp,?_⟩
  intro P p sm valid y X _ _ u c hit hc bd j
  have red {e : ℝ} (h : min r capScaleThreshold ≤ e) : SmallScale P e :=
    ⟨sm.1.trans_le h,sm.2.1.trans_le h,sm.2.2.trans_le h⟩
  have cap := red (min_le_right _ _)
  rw [mul_assoc]
  apply mixed_comp (F:=fun x b => bianchiRows P p ν b y x j) hc bd
  · intro x hx
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with z hz
    have h := area_bianchi_joint_smooth cap (valid y) le hit hz j
    exact contDiffAt_const.mul (h.comp (c u) (contDiffAt_id.prodMk contDiffAt_const))
  intro i hi'
  have val := get i (red (min_le_left _ _)) (valid y) _ hit j
  apply (val.mono (Subset.refl _) (mul_le_mul_of_nonneg_right (up i hi')
    (Real.rpow_nonneg P.ha.le _))).congr
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with z hz
  exact bianchi_iterated cap valid le ν y hz j i _ hit

end Ricci5.Kummer.RealGeometry
