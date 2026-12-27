import Ricci5.KummerOrbitScaleNormalize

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

set_option synthInstance.maxHeartbeats 500000
local instance instScaleHolderTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ι → ℝ} {X : ι → C2 → E} {r : ℝ} {k : ℕ}

def WeightedInterior (δ : ι → ℝ) (X : ι → C2 → E) (r : ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ j ≤ k, ∀ x ∈ ball (0:C2) r,
    ‖iteratedFDeriv ℝ j (X i) x‖ ≤ C * δ i ∧
    ∀ y ∈ ball (0:C2) r, ∀ α ∈ Ioc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ j (X i) x - iteratedFDeriv ℝ j (X i) y‖ ≤ C * δ i * dist x y ^ α

theorem weighted_interior (dp : ∀ i, 0 < δ i)
    (sm : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x)
    (bd : UniformJetSup (fun i => (δ i)⁻¹ • X i) (k+1)) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    WeightedInterior δ X r k := by
  let B := fun i => (δ i)⁻¹ • X i
  have sub : ball (0:C2) r ⊆ modeBall := ball_subset_ball hr.2.le
  have sb (i) : ContDiffOn ℝ ∞ (B i) modeBall :=
    fun x hx => ((sm i x hx).const_smul _).contDiffWithinAt
  obtain ⟨D,_,d⟩ := bd r hr
  obtain ⟨L,lp,lip⟩ := bd.lip sb hr
  let C := max (Real.sqrt D) L
  have cp : 0 ≤ C := lp.trans (le_max_right _ _)
  refine ⟨C,cp,?_⟩
  intro i j hj x hx
  have e (z) (hz : z ∈ ball (0:C2) r) :
      iteratedFDeriv ℝ j (X i) z = δ i • iteratedFDeriv ℝ j (B i) z := by
    have sj : ContDiffAt ℝ j (B i) z :=
      ((sb i).contDiffAt (isOpen_ball.mem_nhds (sub hz))).of_le (by simp)
    rw [←iteratedFDeriv_const_smul_apply sj]
    unfold B
    rw [smul_inv_smul₀ (dp i).ne']
  constructor
  · rw [e x hx,norm_smul,Real.norm_eq_abs,abs_of_pos (dp i),mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (dp i).le
    apply le_trans _ (le_max_left _ _)
    apply multi_norm_of_unit_ball
    intro v hv
    obtain ⟨l,hs,hl,eq⟩ := smooth_direction_list isOpen_ball (sb i) v hv
    rw [eq _ (sub hx)]
    exact Real.le_sqrt_of_sq_le (d i l hs (by omega) x (ball_subset_closedBall hx))
  intro y hy α ha
  rw [e x hx,e y hy,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (dp i),
    mul_comm C,mul_assoc,←dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (dp i).le
  apply (lip j hj i x hx y hy).trans
  have lt : dist x y ≤ 1 := by
    linarith [hr.2,mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y 0]
  apply mul_le_mul (le_max_right _ _) _ dist_nonneg cp
  simpa using Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg (x:=x) (y:=y)) lt ha.1.le ha.2

variable {W Z : ι → C2 → ChartTriple}
theorem weighted_spatial_estimate (dp : ∀ i, 0 < δ i) {D K : ℝ} (db : ∀ i, δ i ≤ D)
    (sys : InteriorSystem (fun i x => coupledSymbol (W i x) (Z i x)) Z)
    (low : ∀ i x, x ∈ modeBall → ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (Z i) x‖ ≤ K * δ i)
    (sw : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (W i) x)
    (w : ∀ n, UniformJetSup W n)
    (src : ∀ n, UniformMass (scaledForcing δ W) n)
    (eq : ∀ i : BallDirections ι, ∀ x ∈ modeBall, ∀ j,
      balanceVariation j (W i.1 x) (Z i.1 x) (dirField W i x) (dirField Z i x) = 0) :
    ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ Z r n := by
  intro r hr n
  have h := normalize_equation dp db sys low sw w src eq
  exact weighted_interior dp (fun i => (sys.closed i).reg) (h.all_sup (n+1)) hr

end Ricci5.Kummer.Forms.IndependentMarking
