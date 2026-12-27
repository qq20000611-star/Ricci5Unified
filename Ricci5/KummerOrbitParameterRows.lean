import Ricci5.KummerOrbitNaturalInputs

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


open scoped Matrix.Norms.Operator
abbrev BalanceCoefficients := WedgeRows × WedgeRows × (Fin 3 → Period)

def axisField (M : IndependentMarking) (A : Mat) (i : ChartIndex) (x : C2) : ChartTriple :=
  fun k => M.markedTest (axis (A k)) i x

def axisSymbol (M : IndependentMarking) (A : Mat) (i : ChartIndex) (x : C2) : WedgeRows :=
  let _ := two_finite
  (Matrix.mulVecLin A).toContinuousLinearMap.comp (M.localRows i x)

def balanceCoefficients (M : IndependentMarking) (A : Mat) (i : ChartIndex) (x : C2) :
    BalanceCoefficients :=
  (M.localRows i x,M.axisSymbol A i x, fun j k =>
    formPfCross (M.axisField A i x j) (M.axisField A i x k) / (2 * Complex.normSq i.areaCoefficient))

theorem axisSymbol_eval (M : IndependentMarking) (A : Mat) (i : ChartIndex) (x : C2)
    (B : Two) (k : Fin 3) :
    M.axisSymbol A i x B k =
      formPfCross B (M.axisField A i x k) / (2 * Complex.normSq i.areaCoefficient) := by
  change ∑ j, A k j * (formPfCross B (M.markedTest (component j) i x) /
    (2 * Complex.normSq i.areaCoefficient)) = _
  rw [axisField,axis,←M.plane_value,markedPlane,cross_linear,Fin.sum_univ_three]
  ring

theorem balance_coefficients_smooth {M : Labels → IndependentMarking} {A : Labels → Mat}
    {u : Labels} (hm : ∀ b, FrameSmoothAt (fun t => (M t).tip b) u)
    (ha : ContDiffAt ℝ ∞ A u) (i : ChartIndex) (x : C2) :
    ContDiffAt ℝ ∞ (fun z : Labels × C2 => (M z.1).balanceCoefficients (A z.1) i z.2) (u,x) := by
  let _ := two_finite
  have h (b : Tip) : FrameSmoothAt (fun z : Labels × C2 => (M z.1).tip b) (u,x) :=
    FrameSmoothAt.comp (m:=fun t => (M t).tip b) (y:=(u,x)) (f:=Prod.fst) (hm b) contDiffAt_fst
  have sm : ContDiffAt ℝ ∞ (fun z : Labels × C2 =>
      fun j => (M z.1).markedTest (component j) i z.2) (u,x) :=
    contDiffAt_pi.mpr fun j => marked_joint (M:=M ∘ Prod.fst) h contDiffAt_snd (component j) i
  have af : ContDiffAt ℝ ∞ (fun z : Labels × C2 => (M z.1).axisField (A z.1) i z.2) (u,x) := by
    have eq (z : Labels × C2) : (M z.1).axisField (A z.1) i z.2 =
        matrixActionMap (A z.1) (fun j => (M z.1).markedTest (component j) i z.2) := by
      funext j
      rw [axisField,axis,←(M z.1).plane_value]
      rfl
    simp_rw [eq]
    exact (matrixActionMap.contDiff.contDiffAt.comp _ (ha.comp _ contDiffAt_fst)).clm_apply sm
  apply (local_rows_joint (M:=M ∘ Prod.fst) h contDiffAt_snd i).prodMk
  apply ContDiffAt.prodMk
  · rw [←contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro D
    rw [contDiffWithinAt_univ,contDiffAt_pi]
    intro j
    simp only [axisSymbol_eval]
    have hj := contDiffAt_pi.mp af j
    exact (((pf_smooth.contDiffAt.comp _ (contDiffAt_const.add hj)).sub contDiffAt_const).sub
      (pf_smooth.contDiffAt.comp _ hj)).div_const _
  · apply contDiffAt_pi.mpr
    intro j
    apply contDiffAt_pi.mpr
    intro k
    have hj := contDiffAt_pi.mp af j
    have hk := contDiffAt_pi.mp af k
    exact (((pf_smooth.contDiffAt.comp _ (hj.add hk)).sub (pf_smooth.contDiffAt.comp _ hj)).sub
      (pf_smooth.contDiffAt.comp _ hk)).div_const _


theorem balance_coefficients_frame (M : IndependentMarking) (A : Mat)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) :
    let c := M.balanceCoefficients A F.index F.parameter.val
    c.2.2 = M.axisGram A y ∧
      ∀ a : RealCovector, SmoothCovector a →
        let D := exactTest a F.index F.parameter.val
        c.1 D = M.pairedDerivative a y ∧ c.2.1 D = A *ᵥ M.pairedDerivative a y := by
  constructor
  · funext j k
    rw [M.axis_gram_pf]
    exact ((M.marked_regular (e:=axis (A j)) rfl).pair_frame
      (M.marked_regular (e:=axis (A k)) rfl) F hf).symm
  · intro a ha D
    have e : M.localRows F.index F.parameter.val D = M.pairedDerivative a y :=
      funext fun j => (M.wedgeMoment_frame ha (e:=component j) rfl F hf).symm
    exact ⟨e,congrArg (fun w => A *ᵥ w) e⟩

theorem exact_energy_chart (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {y : Resolved}
    (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    {a : RealCovector} (ha : SmoothCovector a) {ε C : ℝ} (cp : 0 < C)
    (symb : ∀ D : Two, ε * ‖D‖^2 + formPf D ≤ C * ‖M.localRows F.index F.parameter.val D‖^2) :
    ε * ‖exactTest a F.index F.parameter.val‖^2 ≤
      (C + Complex.normSq F.index.areaCoefficient) * M.exactEnergy a y := by
  let d := Complex.normSq F.index.areaCoefficient
  let X := exactTest a F.index F.parameter.val
  have b := symb X
  rw [show M.localRows F.index F.parameter.val X = M.pairedDerivative a y from
    ((M.balance_coefficients_frame 1 F hf).2 a ha).1] at b
  have eq : formPf X = (M.positiveEnergy a y - M.negativeEnergy a y) * d := by
    rw [M.energy_split h ha,M.exactSquare_frame ha F hf]
    exact (div_mul_cancel₀ _ (right_ne_zero_of_mul (area_nonzero F.index))).symm
  have row : ‖M.pairedDerivative a y‖^2 ≤ M.rowEnergy a y := by
    let v := M.pairedDerivative a y
    have e : 0 ≤ M.rowEnergy a y := Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_self_nonneg (v i)
    apply (Real.le_sqrt (norm_nonneg _) e).mp
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (Real.le_sqrt (norm_nonneg _) e).mpr
    rw [Real.norm_eq_abs,sq_abs,sq]
    exact Finset.single_le_sum (f:=fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [eq] at b
  have dn : 0 ≤ d := Complex.normSq_nonneg _
  obtain ⟨pp,np⟩ := M.energy_signs h a y
  change ε * ‖X‖^2 ≤ (C+d) * (M.positiveEnergy a y + M.negativeEnergy a y)
  nlinarith only [b,mul_le_mul_of_nonneg_left (row.trans (M.energy_window h a y (det y) le_rfl).1) cp.le,
    mul_nonneg dn pp,mul_nonneg cp.le np]

end Ricci5.Kummer.Forms.IndependentMarking
