import Ricci5.KummerCoulombCoercive

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Coercivity of the scalar part of the joint adjoint, modulo one
Jacobian whose integral vanishes. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

def jointTest (M : IndependentMarking) (g : GaugeMetric) (r : Probe)
    (f : RowFunctions) (j : Probe) (y : Resolved) :=
  M.gaugeB g r j y + M.rowTest f j.val y

theorem row_coframe (M : IndependentMarking) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) (r : Probe) (H : GaugeFrame)
    (z : Resolved) (x : GaugeVector)
    (e : scalarDifferential M.atlas r.val z = gaugeCombination M.atlas H x z) :
    M.rowTest f r.val z = ∑ i, x i * M.rowTest f (H i).val z := by
  let F := M.atlas.frame z
  have d : chartTest M.atlas r.val z = ∑ i, x i • chartTest M.atlas (H i).val z := by
    apply ContinuousLinearMap.ext
    intro v
    have a := DFunLike.congr_fun e ((realFrame F).symm v)
    simp only [gaugeCombination,_root_.sum_apply,smul_apply,scalarDifferential,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,F,
      ContinuousLinearEquiv.apply_symm_apply] at a
    simp only [_root_.sum_apply,smul_apply,chartTest]
    exact a
  unfold rowTest
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [M.jacobian_formula (hf k) r.property,d,map_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [M.jacobian_formula (hf k) (H i).property,map_smul,smul_eq_mul,mul_div_assoc]

theorem gauge_local_control (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (S : Finset Probe) (y : Resolved) :
    ∃ b, ∀ᶠ z in 𝓝 y, ∀ (r : Probe) (f : RowFunctions), (∀ i, ScalarSmoothOnK3 (f i)) →
      ProbeControl b (∑ j ∈ S, (M.gaugeB g r j z)^2) (-M.rowTest f r.val z)
        (fun j => M.jointTest g r f j z) := by
  classical
  obtain ⟨H,hi,inj,span⟩ := gauge_frame_exists M.atlas y
  obtain ⟨n,near⟩ := M.gauge_local_bound h g S y H inj
  refine ⟨(n,Finset.univ.image H),?_⟩
  filter_upwards [span,near] with z sp bd
  intro r f hf
  obtain ⟨x,eq⟩ := sp r
  let K := (n:ℝ) + 1
  let T (i) := M.jointTest g r f (H i) z
  have col (j : Probe) : M.gaugeColumn g H j (z,x) = M.gaugeB g r j z := by
    rw [M.gaugeColumn_eval,gaugeB,eq]
  have ident : M.gaugeEnergy g H (z,x) =
      (∑ i, x i * T i) - M.rowTest f r.val z := by
    rw [M.row_coframe hf r H z x eq]
    simp only [gaugeEnergy,col,T,jointTest,mul_add,Finset.sum_add_distrib,add_sub_cancel_right]
  have est := bd x
  simp only [col,ident] at est
  have young : K * (∑ i, x i * T i) ≤ (∑ i, (x i)^2) + K^2 * ∑ i, (T i)^2 := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - K*T i), sq_nonneg (x i + K*T i)]
  change (∑ j ∈ S, (M.gaugeB g r j z)^2) ≤
    K * (-M.rowTest f r.val z + K * ∑ j ∈ Finset.univ.image H, (M.jointTest g r f j z)^2)
  rw [Finset.sum_image hi.injOn]
  change (∑ j ∈ S, (M.gaugeB g r j z)^2) ≤ K * (-M.rowTest f r.val z + K * ∑ i, (T i)^2)
  unfold K at *
  linarith only [young,est]

theorem gauge_global_control (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (S : Finset Probe) :
    ∃ b : ProbeBound, S ⊆ b.2 ∧ ∀ z (r : Probe) (f : RowFunctions), (∀ i, ScalarSmoothOnK3 (f i)) →
      ProbeControl b (∑ j ∈ S, (M.gaugeB g r j z)^2) (-M.rowTest f r.val z)
        (fun j => M.jointTest g r f j z) := by
  classical
  let A (b : ProbeBound) := {z | ∀ (r : Probe) (f : RowFunctions), (∀ i, ScalarSmoothOnK3 (f i)) →
      ProbeControl b (∑ j ∈ S, (M.gaugeB g r j z)^2) (-M.rowTest f r.val z)
        (fun j => M.jointTest g r f j z)}
  have mon : Monotone A := fun _ _ ab _ hz r f hf =>
    (hz r f hf).mono (Finset.sum_nonneg fun _ _ => sq_nonneg _) ab
  obtain ⟨b,all⟩ := probe_cover (show IsCompact (Set.univ : Set Resolved) from isCompact_univ) A mon
    (fun y _ => M.gauge_local_control h g S y)
  exact ⟨b ⊔ (0,S),(show (0,S) ≤ b ⊔ (0,S) from le_sup_right).2,
    fun z => mon le_sup_left (interior_subset (all (mem_univ z)))⟩

end Ricci5.Kummer.Forms.IndependentMarking
