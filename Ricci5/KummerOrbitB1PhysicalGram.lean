import Ricci5.KummerOrbitB1PhysicalMetric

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
local instance instOrbitB1PhysicalGramTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! In an orthonormal frame each mode carries two inverse powers of
length. Both factors cancel with the four powers in the volume. -/
namespace Length

variable {P : BackgroundScale} {R l : ℝ}

theorem tensor_scale (l : ℝ) (t : ModeSlice P R) (b : Tip) (j : Fin 3) (y : Resolved)
    (v w : RTangent y) :
    t.M.globalModeTensor t.A t.seq (t.Q b) j y (l • v) (l • w) =
      l^2 * t.M.globalModeTensor t.A t.seq (t.Q b) j y v w := by
  rw [globalModeTensor, globalModeTensor, map_smul]
  let u := t.M.limitOperator t.A t.seq j y v
  have eq : ![l • u,l • w] = fun i : Fin 2 => l • (![u,w] i) := by
    funext i; fin_cases i <;> rfl
  rw [eq,(t.Q b y).map_smul_univ (fun _ => l) ![u,w],Fin.prod_univ_two,smul_eq_mul,←sq]

def gram (l : ℝ) (t : ModeSlice P R) (E : TangentBases) (i k : ModeIndex) :=
  ∫ y, ∑ r, ∑ q, t.M.modeFamily t.A t.seq t.Q i y (E y r) (E y q) *
    t.M.modeFamily t.A t.seq t.Q k y (E y r) (E y q) ∂measure l

theorem gram_eq (hl : 0 < l) (t : ModeSlice P R) (E : TangentBases) :
    gram l t E = t.M.tensorGram t.A t.seq t.Q (scaleBasis hl E) := by
  funext i k
  rw [gram,tensorGram,measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0 ≤ l^4),
    smul_eq_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Finset.mul_sum,scaleBasis_apply,modeFamily,tensor_scale]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  ring

omit flatShapeData in
theorem jets_scale (a : ℝ) (f : Labels → ℝ) (d : List Labels) :
    labelJet d (a • f) = a • labelJet d f := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    funext u
    rw [labelJet,ih,fderiv_const_smul_field]
    rfl

theorem tensorLabel_scale (l : ℝ) (s : Labels → ModeSlice P R) (b : Tip) (j : Fin 3)
    (d : List Labels) (u : Labels) (y : Resolved) (v w : RTangent y) :
    tensorLabel s b j d u y (l • v) (l • w) = l^2 * tensorLabel s b j d u y v w := by
  simp only [tensorLabel,tensor_scale]
  exact congrFun (jets_scale (l^2)
    (fun t => (s t).M.globalModeTensor (s t).A (s t).seq ((s t).Q b) j y v w) d) u

theorem square_scale (hl : 0 < l) (s : Labels → ModeSlice P R) (b : Tip) (j : Fin 3)
    (d : List Labels) (u : Labels) (y : Resolved) (E : TangentBases) :
    labelSquare s b j d u y (scaleBasis hl E y) = l^4 * labelSquare s b j d u y (E y) := by
  simp only [labelSquare,scaleBasis_apply,tensorLabel_scale,mul_pow,←pow_mul,Finset.mul_sum]

end Length

end Ricci5.Kummer.Forms.IndependentMarking
