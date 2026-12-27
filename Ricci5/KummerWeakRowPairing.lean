import Ricci5.KummerWeakRowSolution

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The transposed equation for actual global real covectors, its necessary
compatibility condition, and agreement with the classical equation. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

def dualDensity (M : IndependentMarking) (f : RowFunctions) (a : RealCovector) (y : Resolved) :=
  let F := M.atlas.frame y
  ∑ i, wedgeBracket (M.blockForm F.index F.parameter.val i) (chartTest M.atlas (f i) y)
    (covChart a F.index F.parameter.val) / (2 * Complex.normSq F.index.areaCoefficient)

def WeakEquation (M : IndependentMarking) (u : Resolved → Period) (a : RealCovector) : Prop :=
  ∀ f : RowFunctions, (∀ i, ScalarSmoothOnK3 (f i)) →
    Integrable (M.dualDensity f a) flatMeasure ∧
      rowFunctional u f = -∫ y, M.dualDensity f a y ∂flatMeasure

def weakForm (P : BackgroundScale) {S : Finset Probe} (w : ↥S → Lp ℝ 2 flatMeasure) :
    RealCovector := fun y => ∑ j : ↥S, w j y • scalarDifferential P j.val.val y

theorem weakForm_density (M : IndependentMarking) {S : Finset Probe}
    (w : ↥S → Lp ℝ 2 flatMeasure) {f : RowFunctions} (hf : ∀ i, ScalarSmoothOnK3 (f i))
    (y : Resolved) :
    M.dualDensity f (weakForm M.atlas w) y =
      ∑ j : ↥S, w j y * M.rowTest f j.val.val y := by
  let F := M.atlas.frame y
  have eq : covChart (weakForm M.atlas w) F.index F.parameter.val =
      ∑ j : ↥S, w j y • chartTest M.atlas j.val.val y := by
    apply ContinuousLinearMap.ext
    intro v
    rw [covChart_eval]
    unfold weakForm
    simp only [_root_.sum_apply,smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    have e := congrArg (fun a : ChartDual => a v) (scalarDifferential_eval M.atlas j.val.property F)
    change covChart (scalarDifferential M.atlas j.val.val) F.index F.parameter.val v = chartTest M.atlas j.val.val y v at e
    rw [covChart_eval] at e
    exact congrArg (fun t : ℝ => w j y • t) e
  unfold dualDensity
  dsimp only
  rw [eq]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold rowTest
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [M.jacobian_formula (hf i) j.val.property,mul_div_assoc]

theorem WeakPaired.toEquation {M : IndependentMarking} {u : Resolved → Period}
    {S : Finset Probe} {w : ↥S → Lp ℝ 2 flatMeasure} (h : M.WeakPaired u S w) :
    M.WeakEquation u (weakForm M.atlas w) := by
  intro f hf
  obtain ⟨hi,eq⟩ := h f hf
  rw [show M.dualDensity f (weakForm M.atlas w) =
    fun y => ∑ j : ↥S, w j y * M.rowTest f j.val.val y from funext (M.weakForm_density w hf)]
  exact ⟨integrable_finsetSum _ (fun j _ => hi j),by rw [integral_finsetSum _ (fun j _ => hi j),eq]⟩

def singleRow (k : Fin 3) (g : Resolved → ℝ) : RowFunctions :=
  fun i => if i = k then g else 0

theorem singleRow_smooth (k : Fin 3) {g : Resolved → ℝ} (hg : ScalarSmoothOnK3 g) :
    ∀ i, ScalarSmoothOnK3 (singleRow k g i) := by
  intro i
  unfold singleRow
  split
  · exact hg
  · exact contMDiff_const

theorem singleRow_pair (u : Resolved → Period) (k : Fin 3) (g : Resolved → ℝ) :
    rowFunctional u (singleRow k g) = ∫ y, g y * u y k ∂flatMeasure := by
  unfold rowFunctional
  simp [singleRow,ite_apply]

theorem WeakEquation.zero_moment {M : IndependentMarking} {u : Resolved → Period}
    {a : RealCovector} (h : M.WeakEquation u a) : moment u = 0 := by
  funext k
  let f := singleRow k (fun _ => (1:ℝ))
  have z (i y) : chartTest M.atlas (f i) y = 0 := by
    unfold f singleRow
    split <;> simp [chartTest,inCoordinates,Function.comp_def]
  have e := (h f (singleRow_smooth k contMDiff_const)).2
  rw [singleRow_pair] at e
  change (∫ y, u y k ∂flatMeasure) = 0
  simpa only [one_mul,dualDensity,z,map_zero,LinearMap.zero_apply,zero_div,
    Finset.sum_const_zero,integral_zero,neg_zero] using e

/-- Solvability of the full distributional equation on each fibre satisfying
the algebraic gap. Neither the test set nor the coefficients depend on f. -/
theorem weak_range_iff (M : IndependentMarking) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {u : Resolved → Period} (hu : SmoothRows u) :
    (∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
      M.WeakEquation u (weakForm M.atlas w)) ↔ moment u = 0 := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.zero_moment
  · intro z
    obtain ⟨S,w,h⟩ := M.weak_row_solve gap hu z
    exact ⟨S,w,h.toEquation⟩

theorem dualDensity_product (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {f : RowFunctions} (hf : ∀ i, ScalarSmoothOnK3 (f i)) (y : Resolved) :
    M.dualDensity f a y =
      (∑ i, M.pairedDerivative (cutCov (f i) a) y i) - ∑ i, f i y * M.pairedDerivative a y i := by
  let F := M.atlas.frame y
  let R := M.pairRows F.index F.parameter.val
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = R (dOne (covChart (cutCov (f i) a) F.index) F.parameter.val) i -
    f i y * R (dOne (covChart a F.index) F.parameter.val) i
  rw [dOne_cut a ha (hf i) F,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_sub_cancel_left]
  rfl

theorem classical_is_weak (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a) :
    M.WeakEquation (M.pairedDerivative a) a := by
  intro f hf
  let G (i : Fin 3) (y : Resolved) := M.pairedDerivative (cutCov (f i) a) y i
  let H (y : Resolved) := ∑ i, f i y * M.pairedDerivative a y i
  have cg (i) : Continuous (G i) := (M.paired_smooth (cutCov_smooth (hf i) ha) i).continuous
  have zg (i) : (∫ y, G i y ∂flatMeasure) = 0 :=
    congrFun (M.paired_zero (cutCov_smooth (hf i) ha)).2 i
  have ch : Continuous H := continuous_finsetSum _ fun i _ =>
    (hf i).continuous.mul (M.paired_smooth ha i).continuous
  have integ {g : Resolved → ℝ} (h : Continuous g) : Integrable g flatMeasure :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ig : Integrable (fun y => ∑ i, G i y) flatMeasure :=
    integ (continuous_finsetSum _ (fun i _ => cg i))
  rw [show M.dualDensity f a = fun y => (∑ i, G i y) - H y from
    funext (M.dualDensity_product ha hf)]
  refine ⟨ig.sub (integ ch),?_⟩
  rw [integral_sub ig (integ ch),integral_finsetSum _ (fun i _ => integ (cg i))]
  simp only [zg,Finset.sum_const_zero,zero_sub,neg_neg]
  rfl

theorem weak_classical_iff (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {u : Resolved → Period} (hu : SmoothRows u) :
    M.WeakEquation u a ↔ M.pairedDerivative a = u := by
  constructor
  · intro h
    funext y k
    let g := fun x => M.pairedDerivative a x k - u x k
    have hg : ScalarSmoothOnK3 g := (M.paired_smooth ha k).sub (hu k)
    have tst := singleRow_smooth k hg
    have eq := ((M.classical_is_weak ha _ tst).2).trans (h _ tst).2.symm
    rw [singleRow_pair,singleRow_pair] at eq
    have integ {q : Resolved → ℝ} (c : Continuous q) :
        Integrable (fun x => g x * q x) flatMeasure :=
      (hg.continuous.mul c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have zero : (∫ x, g x * g x ∂flatMeasure) = 0 := by
      have d : (fun x => g x * g x) =
          fun x => g x * M.pairedDerivative a x k - g x * u x k := by
        funext x; exact mul_sub _ _ _
      rw [d,integral_sub (integ (M.paired_smooth ha k).continuous) (integ (hu k).continuous),eq,sub_self]
    have ae := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (g x)) (integ hg.continuous)).mp zero
    have z := congrFun (Measure.eq_of_ae_eq ae (hg.continuous.mul hg.continuous) continuous_const) y
    exact sub_eq_zero.mp (mul_self_eq_zero.mp z)
  · rintro rfl
    exact M.classical_is_weak ha

end Ricci5.Kummer.Forms.IndependentMarking
