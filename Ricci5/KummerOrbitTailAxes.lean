import Ricci5.KummerOrbitTensorMixed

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
local instance instTailAxesTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open QuatCalc

def tailUnit (B : ChartTriple) : C2 :=
  (Real.sqrt (canonicalMetric B (1,0) (1,0)))⁻¹ • ((1,0):C2)

def tailAxes (B : ChartTriple) := Mode.axes (fun _ => B) 0 (tailUnit B)

variable {B : ChartTriple}

theorem tailUnit_norm (h : UnitWedge B) : tripleMetric B (tailUnit B) (tailUnit B) = 1 := by
  have e : 0 < tripleMetric B (1,0) (1,0) := h.positive (by simp)
  unfold tailUnit
  rw [h.canonical_eq,map_smul (tripleMetric B),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ←mul_assoc,←mul_inv,←sq,Real.sq_sqrt e.le,inv_mul_cancel₀ e.ne']

theorem tailAxes_patch (h : UnitWedge B) : QuaternionPatch (fun _ => B) 0 := by
  refine quaternionPatch_of_closed (fun _ => contDiffAt_const) h ?_
  intro i
  simp [extDeriv]
  exact map_zero _

theorem tailAxes_metric (h : UnitWedge B) (i j) :
    tripleMetric B (tailAxes B i) (tailAxes B j) = (1:Matrix (Fin 4) (Fin 4) ℝ) i j :=
  Mode.axes_gram (tailAxes_patch h) (tailUnit_norm h) i j

def tailBasis (h : UnitWedge B) : Module.Basis (Fin 4) ℝ C2 :=
  Module.Basis.mk (Mode.axes_independent (tailAxes_patch h) (tailUnit_norm h))
    (le_of_eq (Mode.axes_span (tailAxes_patch h) (tailUnit_norm h)).symm)

theorem tailBasis_apply (h : UnitWedge B) (i) : tailBasis h i = tailAxes B i :=
  Module.Basis.mk_apply _ _ i

theorem tailAxes_continuous (h : UnitWedge B) (i : Fin 4) :
    ContinuousAt (fun A => tailAxes A i) B := by
  let v : C2 := (1,0)
  let r := fun A => (Real.sqrt (canonicalMetric A v v))⁻¹
  have pos : 0 < canonicalMetric B v v := by rw [h.canonical_eq]; exact h.positive (by simp [v])
  have cr : ContinuousAt r B :=
    (h.definite.metric_smooth v v).continuousAt.sqrt.inv₀ (Real.sqrt_pos.mpr pos).ne'
  have q (j) : ContinuousAt (fun A => -quatField A j (tailUnit A)) B := by
    have e : (fun A => -quatField A j (tailUnit A)) = fun A => -(r A • quatField A j v) := by
      funext A
      exact congrArg Neg.neg (map_smul (quatField A j) (r A) v)
    rw [e]
    exact (cr.smul (quatField_smooth h j v).continuousAt).neg
  fin_cases i
  · exact cr.smul continuousAt_const
  · exact q 0
  · exact q 1
  · exact q 2

abbrev TensorArray := Fin 3 → Fin 4 → Fin 4 → ℝ

def tailCoord (j : Fin 3) (i k : Fin 4) : TensorArray →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) k).comp
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => Fin 4 → ℝ) i).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => Fin 4 → Fin 4 → ℝ) j))

def tailEval (j : Fin 3) (v w : C2) : TensorArray →L[ℝ] ℝ :=
  ∑ i, ∑ k, (components v i * components w k) • tailCoord j i k

theorem tailEval_apply (j : Fin 3) (v w : C2) (X : TensorArray) :
    tailEval j v w X = ∑ i, ∑ k, (components v i * components w k) * X j i k := by
  simp only [tailEval,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rfl

theorem tailEval_continuous (h : UnitWedge B) (j : Fin 3) (i k : Fin 4) :
    ContinuousAt (fun A => tailEval j (tailAxes A i) (tailAxes A k)) B := by
  have p (a l) : ContinuousAt (fun A => components (tailAxes A a) l) B :=
    (continuous_apply l).continuousAt.comp (components.toContinuousLinearEquiv.continuous.continuousAt.comp
      (tailAxes_continuous h a))
  unfold tailEval
  exact tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun n _ =>
    ((p i m).mul (p k n)).smul continuousAt_const

theorem tailEval_bound (G : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ unitRegion G, ∀ j i k, ‖tailEval j (tailAxes B i) (tailAxes B k)‖ ≤ C := by
  let f := fun A j i k => tailEval j (tailAxes A i) (tailAxes A k)
  have ct : ContinuousOn f (unitRegion G) := by
    intro A ha
    exact (continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i => continuousAt_pi.mpr
      fun k => tailEval_continuous (unitRegion_unit ha) j i k).continuousWithinAt
  obtain ⟨C,bd⟩ := (unitRegion_compact G).exists_bound_of_continuousOn ct
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro A ha j i k
  exact (norm_le_pi_norm (f A j i) k).trans ((norm_le_pi_norm (f A j) i).trans
    ((norm_le_pi_norm (f A) j).trans ((bd A ha).trans (le_max_right _ _))))


variable {c C : ℝ} {a : ModeConstants c C}

/-- Differentiate the array in fixed coordinates before evaluating in a moving basis. -/
def ModeChart.tensorJet (i : ModeChart a) (l : List Labels) (u : Labels) (x : C2) : TensorArray :=
  labelJet l (fun v => i.tensor v x) u

theorem ModeConstants.tensorJet_bound (a : ModeConstants c C) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ModeChart a, ∀ u ∈ a.ball, ∀ x ∈ Metric.ball (0:C2) (1/4),
      ∀ l : List Labels, ShortLabels l → l.length = n → ‖i.tensorJet l u x‖ ≤ K * i.weight := by
  obtain ⟨H,h⟩ := a.tensor_control
  refine ⟨|H n 0|,abs_nonneg _,?_⟩
  intro i u hu x hx l sh len
  have d : ContDiffAt ℝ ∞ (fun v => i.tensor v x) u :=
    (i.tensor_regular u hu x (modeDisk_sub (ball_subset_closedBall hx))).comp
      (f:=fun v : Labels => (v,x)) u (contDiffAt_id.prodMk contDiffAt_const)
  have b : ‖iteratedFDeriv ℝ n (i.weight⁻¹ • (fun v => i.tensor v x)) u‖ ≤ H n 0 :=
    ((h i u hu x hx).2 0 [] (by simp [Short]) le_rfl).2 n
  have p := i.weight_pos
  rw [iteratedFDeriv_const_smul_apply (d.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_comm] at b
  unfold ModeChart.tensorJet
  apply (grid_label_bound d sh).trans
  rw [len]
  exact b.trans (mul_le_mul_of_nonneg_right (le_abs_self _) p.le)

def tailSquare (B : ChartTriple) (X : TensorArray) (j : Fin 3) : ℝ :=
  ∑ q, ∑ k, (tailEval j (tailAxes B q) (tailAxes B k) X)^2

theorem ModeConstants.tailSquare_bound (a : ModeConstants c C) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ModeChart a, ∀ u ∈ a.ball, ∀ x ∈ Metric.ball (0:C2) (1/4),
      ∀ l : List Labels, ShortLabels l → l.length = n → ∀ j : Fin 3,
        tailSquare (i.frame u x) (i.tensorJet l u x) j ≤ K * i.weight^2 := by
  obtain ⟨D,d,hd⟩ := tailEval_bound (a.H 0 0)
  obtain ⟨H,_,hh⟩ := a.tensorJet_bound n
  refine ⟨16*(D*H)^2,by positivity,?_⟩
  intro i u hu x hx l sh len j
  let B := i.frame u x
  let T := i.tensorJet l u x
  have b (q k : Fin 4) : (tailEval j (tailAxes B q) (tailAxes B k) T)^2 ≤ (D*(H*i.weight))^2 := by
    rw [←sq_abs,←Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (((tailEval j (tailAxes B q) (tailAxes B k)).le_opNorm T).trans
      (mul_le_mul (hd B (i.frame_mem hu hx) j q k) (hh i u hu x hx l sh len) (norm_nonneg _) d)) 2
  calc
    _ ≤ ∑ _q : Fin 4, ∑ _k : Fin 4, (D*(H*i.weight))^2 :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ => b q k
    _ = _ := by simp; ring

end Ricci5.Kummer.Forms.IndependentMarking
