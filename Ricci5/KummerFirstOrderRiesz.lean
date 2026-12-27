import Ricci5.KummerFirstOrderDistribution

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Represent each bounded distributional derivative by a single L² field
valid for all compactly supported smooth scalar tests. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open scoped RealInnerProductSpace

def chartScalarTests : Submodule ℝ (C2 → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  zero_mem' := ⟨contDiff_const,.zero⟩
  add_mem' := fun {_ _} h k => ⟨h.1.add k.1,h.2.add k.2⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, h.2.smul_left (f:=fun _ => c)⟩

theorem chartScalarTests.data (φ : chartScalarTests) :
    ContDiff ℝ ∞ φ.val ∧ HasCompactSupport φ.val := φ.property

theorem chartScalarTests.mem (φ : chartScalarTests) : MemLp φ.val 2 windowHaar :=
  (chartScalarTests.data φ).1.continuous.memLp_of_hasCompactSupport (chartScalarTests.data φ).2

def chartTestInclusion : chartScalarTests →ₗ[ℝ] Lp ℝ 2 windowHaar where
  toFun φ := (chartScalarTests.mem φ).toLp φ.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def chartDerivFunctional {f : C2 → ℝ} (hf : MemLp f 2 windowHaar) (v : C2) :
    chartScalarTests →ₗ[ℝ] ℝ where
  toFun φ := -(∫ x, f x * fderiv ℝ φ.val x v ∂windowHaar)
  map_add' φ ψ := by
    obtain ⟨s,c⟩ := chartScalarTests.data φ
    obtain ⟨r,d⟩ := chartScalarTests.data ψ
    change -(∫ x, f x * fderiv ℝ (φ.val + ψ.val) x v ∂windowHaar) = _
    simp only [fderiv_add (s.differentiable (by simp) _) (r.differentiable (by simp) _),
      _root_.add_apply,mul_add]
    have i : Integrable (fun x => f x * fderiv ℝ φ.val x v) windowHaar :=
      hf.integrable_mul (chartDir_L2 s c v)
    have j : Integrable (fun x => f x * fderiv ℝ ψ.val x v) windowHaar :=
      hf.integrable_mul (chartDir_L2 r d v)
    rw [integral_add i j,neg_add]
  map_smul' a φ := by
    obtain ⟨s,c⟩ := chartScalarTests.data φ
    change -(∫ x, f x * fderiv ℝ (a • φ.val) x v ∂windowHaar) =
      a * -(∫ x, f x * fderiv ℝ φ.val x v ∂windowHaar)
    simp only [fderiv_const_smul (s.differentiable (by simp) _),
      _root_.smul_apply,smul_eq_mul,mul_left_comm (f _) a,
      integral_const_mul,mul_neg]

def ChartWeakDerivative (f : C2 → ℝ) (v : C2) (g : C2 → ℝ) : Prop :=
  MemLp g 2 windowHaar ∧ ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, f x * fderiv ℝ φ x v ∂windowHaar) = -(∫ x, g x * φ x ∂windowHaar)

theorem chartDerivative_represent {f : C2 → ℝ} (hf : MemLp f 2 windowHaar)
    (v : C2) {L : ℝ} (hl : 0 ≤ L)
    (bd : ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * fderiv ℝ φ x v ∂windowHaar)^2 ≤ L * ∫ x, φ x ^ 2 ∂windowHaar) :
    ∃ g : C2 → ℝ, ChartWeakDerivative f v g ∧ (∫ x, g x ^ 2 ∂windowHaar) ≤ (L+1)^2 := by
  have bound (φ : chartScalarTests) :
      (chartDerivFunctional hf v φ)^2 ≤ (L+1)^2 * ‖chartTestInclusion φ‖^2 := by
    change (-(∫ x, f x * fderiv ℝ φ.val x v ∂windowHaar))^2 ≤
      (L+1)^2 * ‖(chartScalarTests.mem φ).toLp φ.val‖^2
    rw [neg_sq,chartNorm_sq]
    obtain ⟨s,c⟩ := chartScalarTests.data φ
    exact (bd _ s c).trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg L])
      (integral_nonneg fun _ => sq_nonneg _))
  obtain ⟨g,ng,eq⟩ := hilbert_lift_functional _ _ (by positivity : 0 < L+1) bound
  refine ⟨g,⟨Lp.memLp g,?_⟩,?_⟩
  · intro φ hs hc
    let ψ : chartScalarTests := ⟨φ,hs,hc⟩
    have he := eq ψ
    change ⟪g,(chartScalarTests.mem ψ).toLp ψ.val⟫ =
      -(∫ x, f x * fderiv ℝ φ x v ∂windowHaar) at he
    rw [MeasureTheory.L2.inner_def] at he
    have eg : (∫ x, ⟪g x, ((chartScalarTests.mem ψ).toLp ψ.val) x⟫ ∂windowHaar) =
        ∫ x, g x * φ x ∂windowHaar := by
      apply integral_congr_ae
      filter_upwards [(chartScalarTests.mem ψ).coeFn_toLp] with x hx
      rw [hx,Real.inner_apply,mul_comm]
    rw [eg] at he
    rw [he,neg_neg]
  · rw [←chartNorm_sq (Lp.memLp g),Lp.toLp_coeFn]
    exact pow_le_pow_left₀ (norm_nonneg _) ng 2

theorem CompactMatrixSystem.weak_jet {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K) :
    ∃ (D : JetIndex → C2 → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ d : JetIndex,
      ChartWeakDerivative (w d.2) (tangentBasis d.1) (D d) ∧
        (∫ x, D d x ^ 2 ∂windowHaar) ≤ C := by
  obtain ⟨L,hl,bd⟩ := h.distribution_bound
  choose D hd using fun d : JetIndex =>
    chartDerivative_represent (h.unknown d.2).1 (tangentBasis d.1) hl (bd d)
  exact ⟨D,(L+1)^2,sq_nonneg _,hd⟩

end Ricci5.Kummer.Forms.IndependentMarking
