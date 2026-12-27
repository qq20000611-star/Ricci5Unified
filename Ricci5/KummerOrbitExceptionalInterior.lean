import Ricci5.KummerOrbitExceptionalCut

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

open QuatCalc
variable {o : C2} {r R ρ : ℝ} {B : C2 → ChartTriple} {Γ : C2 → Connection}
  {Ω : Tip → C2 → Two} {κ : C2 → ℝ}

theorem reflected_support_inside (hk : ChartKernel κ) (lt : R < ρ) (o : C2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ closedBall o R,
      tsupport (fun y => chartDilate κ t (x-y)) ⊆ closedBall o ρ := by
  filter_upwards [hk.shrink (sub_pos.mpr lt)] with t ht
  intro x hx
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have ne : chartDilate κ t (x-y) ≠ 0 := hy
  have d := ht (x-y) (subset_tsupport _ ne)
  have e : dist y x < ρ-R := by rwa [dist_comm,dist_eq_norm]
  exact (dist_triangle y x o).trans (by linarith only [e,mem_closedBall.mp hx])

theorem WeakModeSystem.interior_bound (sys : WeakModeSystem (closedBall o ρ) B Γ Ω)
    (hr : 0 < r) (lt : r < R) (le : R < ρ) (hk : ChartKernel κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ b : Tip,
      let W := smoothTwo ((closedBall o ρ).indicator (Ω b)) (chartDilate κ t)
      ContDiff ℝ ∞ W ∧ (∀ x ∈ closedBall o R, extDeriv W x = 0) ∧
      ∀ v : C2, ‖v‖ ≤ 1 →
        (∫ x in closedBall o r, ‖fderiv ℝ W x v‖^2 ∂windowHaar) ≤
          C * ∫ x in closedBall o ρ, ‖Ω b x‖^2 ∂windowHaar := by
  let P := fun x => capSymbol (B x)
  let S := closedBall o ρ
  have sub : closedBall o R ⊆ S := closedBall_subset_closedBall le.le
  have reg : ∀ x ∈ S, ContDiffAt ℝ 2 P x := sys.regular
  obtain ⟨D,dp,lip,bd⟩ := compact_derivative_bounds sys.compact (convex_closedBall o ρ) reg
  obtain ⟨J,jp,cut⟩ := finite_cut_bound (o:=o) hr lt (P:=P)
    (fun x hx => reg x (sub hx)) (fun x hx => sys.elliptic x (sub hx))
  let m := max 1 (∫ z, jetKernelCost κ z ∂windowHaar)
  have mp : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨J*((4*D^2+1)*m^2),by positivity,?_⟩
  filter_upwards [reflected_support_inside hk le o,self_mem_nhdsWithin] with t sup ht
  have tp : 0 < t := ht
  have kt := hk.dilate tp
  intro b W
  let w := S.indicator (Ω b)
  have mw : MemLp w 2 windowHaar :=
    (memLp_indicator_iff_restrict (f:=Ω b) sys.compact.measurableSet).mpr (sys.closed b).1
  let _ : IsFiniteMeasure (windowHaar.restrict S) :=
    ⟨by simpa using sys.compact.measure_lt_top (μ:=windowHaar)⟩
  have wi : Integrable w windowHaar :=
    (integrable_indicator_iff (f:=Ω b) (μ:=windowHaar) sys.compact.measurableSet).mpr
      ((sys.closed b).1.integrable (by norm_num))
  have sm : ContDiff ℝ ∞ W := smoothTwo_regular wi.locallyIntegrable kt.smooth kt.compact
  have cl (x) (hx : x ∈ closedBall o R) : extDeriv W x = 0 :=
    (sys.closed b).smooth_closed sys.compact kt.smooth kt.compact (sup x hx)
  refine ⟨sm,cl,?_⟩
  intro v hv
  obtain ⟨ct,cp,nn⟩ := jetKernelCost_properties kt.smooth kt.compact
  have mass : (∫ z, jetKernelCost (chartDilate κ t) z ∂windowHaar) ≤ m :=
    (chartDilate_cost hk.smooth tp).le.trans (le_max_right _ _)
  obtain ⟨fi,young⟩ := chartMollify_young mw.norm ct cp nn mass mp
  have off (y) (hy : y ∉ S) : w y = 0 := indicator_of_notMem hy _
  have ker (y) (hy : y ∈ S) : P y (w y) = 0 := by
    rw [show w y = Ω b y from indicator_of_mem hy _]
    exact sys.homogeneous b y hy
  have z := cut W sm cl v hv _ (fi.const_mul (4*D^2+1)) (fun x => by positivity)
    (fun x hx => smoothTwo_rowCost wi kt.smooth kt.compact dp lip
      (fun y hy => (reg y hy).differentiableAt (by norm_num)) bd off ker (sub hx) hv)
  rw [integral_const_mul] at z
  have eq : (∫ x, ‖w x‖^2 ∂windowHaar) = ∫ x in S, ‖Ω b x‖^2 ∂windowHaar := by
    rw [←integral_indicator sys.compact.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ closedBall o ρ <;> simp [w,S,hx]
  rw [eq] at young
  apply z.trans
  rw [mul_assoc J,mul_assoc (4*D^2+1)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left young (by positivity)) jp.le

end Ricci5.Kummer.Forms.IndependentMarking
