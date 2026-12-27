import Ricci5.EguchiHansonPowerObservation

/-! Physical dyadic annuli on the regular compactified chart. The volume
bound uses the metric determinant, including the region near the bolt. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments

def distanceR (a : ℝ) (x : OpenChart) := radial a x.val.1

theorem distanceR_gt (ha : 0<a) (x : OpenChart) : a<distanceR a x :=
  radial_gt ha x.property.1

theorem distanceR_pull (ha : 0<a) {y : EulerShell} (h : y∈regularBox a) :
    distanceR a (toOpen ha y)=y.1 := by
  rw [distanceR,toOpen_eq ha h,pull,radial_shrink ha h.1]

theorem distanceR_meas (a : ℝ) : Measurable (distanceR a) := by
  unfold distanceR radial
  fun_prop

def ringSet (a : ℝ) (n : ℕ) : Set OpenChart :=
  distanceR a ⁻¹' Ico (a*2^n) (a*2^(n+1))

theorem measurable_ring (a : ℝ) (n) : MeasurableSet (ringSet a n) :=
  (distanceR_meas a) measurableSet_Ico

theorem rings_disjoint (ha : 0<a) : Pairwise (Function.onFun Disjoint (ringSet a)) := by
  have l {i j : ℕ} (lt : i<j) : Disjoint (ringSet a i) (ringSet a j) := by
    apply Set.disjoint_left.mpr
    intro x u v
    have e : a*2^(i+1) ≤ a*2^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) lt) ha.le
    exact u.2.not_ge (e.trans v.1)
  intro i j h
  exact (lt_or_gt_of_ne h).elim l (fun t => (l t).symm)

theorem rings_cover (ha : 0<a) : (⋃ n, ringSet a n)=univ := by
  apply eq_univ_of_forall
  intro x
  have h : 1 ≤ distanceR a x/a := (one_le_div ha).mpr (distanceR_gt ha x).le
  obtain ⟨n,b,c⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ)<2)
  apply mem_iUnion.mpr
  exact ⟨n,by rw [mul_comm]; exact (le_div_iff₀ ha).mp b,
    by rw [mul_comm]; exact (div_lt_iff₀ ha).mp c⟩

theorem radial_ball_bound (a : ℝ) {R : ℝ} (p : 0<R) :
    endMeasure a (Ioo 0 R ×ˢ (univ : Set EulerAngles)) ≤ ENNReal.ofReal (Real.pi^2 * R^4) := by
  let S := Ioo 0 R ×ˢ (univ : Set EulerAngles)
  have m : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have v : tailBase a S ≤ ENNReal.ofReal R := by
    dsimp only [S,tailBase]
    rw [Measure.prod_prod,measure_univ,mul_one]
    apply (Measure.restrict_le_self _).trans
    rw [Real.volume_Ioo,sub_zero]
  rw [endMeasure,withDensity_apply _ m]
  refine (setLIntegral_mono' (g:=fun _ => ENNReal.ofReal (Real.pi^2*R^3)) m ?_).trans ?_
  · intro y h
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h.1.1.le h.1.2.le 3) (sq_nonneg _))
  · rw [setLIntegral_const]
    refine (mul_le_mul_of_nonneg_left v bot_le).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

def shellFactor (a : ℝ) := Real.pi^2*(2*a)^4

theorem ring_volume (ha : 0<a) (n) : chartVol ha (ringSet a n)≤
    ENNReal.ofReal (shellFactor a*((2:ℝ)^n)^4) := by
  rw [chartVol,Measure.map_apply (toOpen_meas ha) (measurable_ring a n)]
  let R := a*2^(n+1)
  have b := radial_ball_bound a (R:=R) (by unfold R; positivity)
  rw [←endVolume_eq ha le_rfl] at b
  have e : Real.pi^2*R^4=shellFactor a*((2:ℝ)^n)^4 := by unfold R shellFactor; ring
  rw [e] at b
  apply le_trans _ b
  apply measure_mono_ae
  filter_upwards [ae_box ha] with y h
  intro m
  have t : distanceR a (toOpen ha y)<R := m.2
  rw [distanceR_pull ha h] at t
  exact ⟨⟨ha.trans h.1,t⟩,mem_univ _⟩

end Ricci5.EguchiHanson.Link
