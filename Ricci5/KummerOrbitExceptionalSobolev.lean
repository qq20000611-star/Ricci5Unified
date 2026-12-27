import Ricci5.KummerOrbitExceptionalPairing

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

theorem cutoff_chart_order {f χ : C2 → ℝ} {C : ℝ} {S : Set C2} (hf : MemLp f 2 windowHaar)
    (cp : 0 ≤ C) (bd : ∀ v : C2, ‖v‖ ≤ 1 →
      ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      (∫ x, f x * fderiv ℝ φ x v ∂windowHaar)^2 ≤ C * ∫ x, φ x ^ 2 ∂windowHaar)
    (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (sub : tsupport χ ⊆ S)
    (one : ∀ x, |χ x| ≤ 1) : ChartOrder 1 (χ*f) := by
  have hm : MemLp (χ*f) 2 windowHaar :=
    (hs.continuous.memLp_top_of_hasCompactSupport hc windowHaar).mul hf
  rw [ChartOrder]
  refine ⟨hm,?_⟩
  intro i
  let v := tangentBasis i
  let g := (fun x => fderiv ℝ χ x v) * f
  have mg : MemLp g 2 windowHaar :=
    (((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hc.fderiv_apply ℝ v) windowHaar).mul hf
  let A := max 1 ‖v‖
  have ap : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have un : ‖A⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap),inv_mul_le_iff₀ ap,mul_one]
    exact le_max_right _ _
  let D := ∫ x, g x ^ 2 ∂windowHaar
  have dp : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have est (φ : C2 → ℝ) (s : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) :
      (∫ x, (χ*f) x * fderiv ℝ φ x v ∂windowHaar)^2 ≤
        (2*A^2*C + 2*D) * ∫ x, φ x ^ 2 ∂windowHaar := by
    have mp : MemLp φ 2 windowHaar := s.continuous.memLp_of_hasCompactSupport c
    have mq : MemLp (χ*φ) 2 windowHaar :=
      (hs.continuous.memLp_top_of_hasCompactSupport hc windowHaar).mul mp
    have le : (∫ x, (χ*φ) x ^ 2 ∂windowHaar) ≤ ∫ x, φ x ^ 2 ∂windowHaar := by
      simp only [sq]
      apply integral_mono (mq.integrable_mul mq) (mp.integrable_mul mp)
      intro x
      change χ x * φ x * (χ x * φ x) ≤ φ x * φ x
      rw [←sq,mul_pow,←sq_abs (χ x),←sq]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (one _))
    have e := (bd _ un _ (hs.mul s) hc.mul_right (tsupport_mul_subset_left.trans sub)).trans
      (mul_le_mul_of_nonneg_left le cp)
    have z : (∫ x, f x * fderiv ℝ (χ*φ) x v ∂windowHaar)^2 ≤
        A^2 * (C * ∫ x, φ x ^ 2 ∂windowHaar) := by
      have mul := mul_le_mul_of_nonneg_left e (sq_nonneg A)
      rw [←mul_pow,←integral_const_mul] at mul
      simpa only [map_smul,smul_eq_mul,mul_left_comm (f _),mul_inv_cancel_left₀ ap.ne'] using! mul
    have e1 : Integrable (fun x => (χ*f) x * fderiv ℝ φ x v) windowHaar :=
      hm.integrable_mul (chartDir_L2 s c v)
    have e2 : Integrable (fun x => g x * φ x) windowHaar := mg.integrable_mul mp
    have split : (fun x => f x * fderiv ℝ (χ*φ) x v) =
        fun x => (χ*f) x * fderiv ℝ φ x v + g x * φ x := by
      funext x
      rw [fderiv_mul (hs.differentiable (by simp) x) (s.differentiable (by simp) x)]
      simp only [Pi.mul_apply,g,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      ring
    rw [split,integral_add e1 e2] at z
    have aux (a b p : ℝ) (h : (a+b)^2 ≤ A^2*(C*p)) (k : b^2 ≤ D*p) :
        a^2 ≤ (2*A^2*C + 2*D)*p := by nlinarith only [h,k,sq_nonneg (a+2*b)]
    exact aux _ _ _ z (chart_cauchy mg mp)
  obtain ⟨g',dg,_⟩ := chartDerivative_represent hm v (by positivity) est
  exact ⟨g',dg,dg.1⟩

def InteriorOrder (n : ℕ) (o : C2) (ρ : ℝ) (W : C2 → Two) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) ρ, ∀ L : Two →L[ℝ] ℝ,
    ∃ f : C2 → ℝ, ChartOrder n f ∧ HasCompactSupport f ∧
      EqOn f (fun x => L (W x)) (closedBall o r)

theorem WeakModeSystem.order_one {o : C2} {ρ : ℝ} {B : C2 → ChartTriple}
    {Γ : C2 → Connection} {Ω : Tip → C2 → Two}
    (sys : WeakModeSystem (closedBall o ρ) B Γ Ω) (b : Tip) :
    InteriorOrder 1 o ρ (Ω b) := by
  intro r hr L
  let R := (r+ρ)/2
  have lt : r < R := by unfold R;linarith [hr.2]
  have le : R < ρ := by unfold R;linarith [hr.2]
  let χ : ContDiffBump o := ⟨r,R,hr.1,lt⟩
  let f := fun x => L ((closedBall o ρ).indicator (Ω b) x)
  obtain ⟨hf,C,cp,bd⟩ := sys.distribution_estimate (hr.1.trans lt) le b L
  have supp : tsupport (χ : C2 → ℝ) ⊆ closedBall o R := χ.tsupport_eq.subset
  have cc : HasCompactSupport (χ : C2 → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  have order := cutoff_chart_order hf cp bd χ.contDiff cc supp (fun x => by
    rw [abs_of_nonneg χ.nonneg];exact χ.le_one)
  refine ⟨(χ : C2 → ℝ)*f,order,cc.mul_right,?_⟩
  intro x hx
  rw [Pi.mul_apply,χ.one_of_mem_closedBall hx,one_mul]
  unfold f
  rw [indicator_of_mem (closedBall_subset_closedBall hr.2.le hx)]

end Ricci5.Kummer.Forms.IndependentMarking
