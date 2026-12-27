import Ricci5.KummerSmoothJetTransport

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Every order may use a different radius. Smoothness is first obtained
at the chart centre and is then transported, for arbitrary directions,
to the whole open half-ball. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change
local notation "∞" => (⊤ : ℕ∞)

variable {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ m ρ : ℝ} {u h : Tip → ℝ} {w : (Tip → ℝ) → WeightedC2 P p ν α δ}

def SmoothSpatialJets (m : ℝ) (u h : Tip → ℝ) (w : (Tip → ℝ) → WeightedC2 P p ν α δ) : Prop :=
  ∀ n, ∀ d : Fin n → (Tip → ℝ), ∀ y,
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ n (fun v => additiveShift m v (w v) y x) u d)
      (ball (p y).center (δ/2)) ∧
    ∀ i j, ContDiffOn ℝ ∞ (fun x =>
      iteratedFDeriv ℝ n (fun v => additiveHorizontal m v h (w v) y x i j) u d)
      (ball (p y).center (δ/2))

private theorem all_direction_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {x : E} {F : E → ContinuousMultilinearMap ℝ (fun _ : Fin n => Tip → ℝ) Y}
    (reg : ∀ d, (∀ i, ‖d i‖ ≤ 1) → ContDiffAt ℝ ∞ (fun z => F z d) x)
    (d : Fin n → (Tip → ℝ)) : ContDiffAt ℝ ∞ (fun z => F z d) x := by
  let c : ℝ := ‖d‖ + 1
  have cp : 0 < c := by unfold c; positivity
  let v := c⁻¹ • d
  have small (i) : ‖v i‖ ≤ 1 := by
    unfold v
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ cp,mul_one]
    exact (norm_le_pi_norm d i).trans (le_add_of_nonneg_right zero_le_one)
  have eq (z) : (∏ _ : Fin n, c) • F z v = F z d := by
    rw [← (F z).map_smul_univ (fun _ => c) v]
    congr 1
    exact smul_inv_smul₀ cp.ne' d
  apply (contDiffAt_const (c:=∏ _ : Fin n, c) |>.smul (reg v small)).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => (eq z).symm

set_option maxHeartbeats 3300000 in
theorem AdditiveJetOverlap.spatial_smooth (law : AdditiveJetOverlap m ρ h w)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (hu : u ∈ ball (0 : Tip → ℝ) ρ)
    (center : ∀ k n : ℕ, ∀ d : Fin n → (Tip → ℝ), (∀ i, ‖d i‖ ≤ 1) → ∀ y,
      ContDiffAt ℝ k (fun x => iteratedFDeriv ℝ n (fun v => additiveShift m v (w v) y x) u d)
        (p y).center ∧
      ∀ i j, ContDiffAt ℝ k (fun x =>
        iteratedFDeriv ℝ n (fun v => additiveHorizontal m v h (w v) y x i j) u d) (p y).center) :
    SmoothSpatialJets m u h w := by
  intro n d y
  let V (z : Resolved) (r : E) := iteratedFDeriv ℝ n (fun v => additiveShift m v (w v) z r) u
  let K (z : Resolved) (i j : I) (r : E) :=
    iteratedFDeriv ℝ n (fun v => additiveHorizontal m v h (w v) z r i j) u
  let B (z : Resolved) (r : E) := Matrix.of fun i j => K z i j r d
  have point (x : E) (hx : x ∈ ball (p y).center (δ/2)) :
      ContDiffAt ℝ ∞ (fun r => V y r d) x ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun r => B y r i j) x := by
    obtain ⟨z,F,hit,pair,sm,unit⟩ := smooth_center_pair valid hd y x
      (ball_subset_ball (half_lt_self hd).le hx)
    have hz : F x ∈ ball (p z).center (δ/2) := by rw [hit]; exact mem_ball_self (half_pos hd)
    have eq := law y x hx z F hz pair
    constructor
    · apply transport_vector_smooth (w:=fun r => V z r d) sm unit
        (eq.mono fun r hr => (hr u hu n d).1)
      rw [hit]
      apply all_direction_smooth (F:=V z)
      intro e he
      exact contDiffAt_infty.mpr fun k => (center k n e he z).1
    intro i j
    apply transport_tensor_smooth (A:=B y) (B:=B z) (b:=(p z).scale P ^ 2) sm
      (sq_pos_of_pos (valid y).scale_pos).ne' (eq.mono fun r hr => (hr u hu n d).2) _ i j
    intro a b
    rw [hit]
    apply all_direction_smooth (F:=K z a b)
    intro e he
    exact contDiffAt_infty.mpr fun k => (center k n e he z).2 a b
  exact ⟨fun x hx => (point x hx).1.contDiffWithinAt,
    fun i j x hx => ((point x hx).2 i j).contDiffWithinAt⟩

end Ricci5.Kummer.RealGeometry
