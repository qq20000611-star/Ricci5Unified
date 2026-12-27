import Ricci5.KummerChartOrder

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Commutation in a single matrix entry. Move one derivative onto the
weak field and integrate the coefficient correction once in the other direction. -/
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


theorem chartDir_commute {φ : C2 → ℝ} (hs : ContDiff ℝ ∞ φ) (u v x : C2) :
    jetKernelDir (jetKernelDir φ u) v x = jetKernelDir (jetKernelDir φ v) u x := by
  have diff := (hs.fderiv_right (m:=1)
    (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).differentiable (by norm_num) x
  have rule (w : C2) : fderiv ℝ (jetKernelDir φ w) x =
      ((ContinuousLinearMap.apply ℝ ℝ) w).comp (fderiv ℝ (fderiv ℝ φ) x) :=
    (((ContinuousLinearMap.apply ℝ ℝ) w).hasFDerivAt.comp x diff.hasFDerivAt).fderiv
  change fderiv ℝ (jetKernelDir φ u) x v = fderiv ℝ (jetKernelDir φ v) x u
  rw [rule,rule]
  exact (hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq v u

theorem chartDir_commuted_pair {a f g r φ : C2 → ℝ} {u v : C2}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hf : MemLp f 2 windowHaar) (du : ChartWeakDerivative f u g)
    (dv : ChartWeakDerivative f v r) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, a x * (jetKernelDir φ v x * g x) ∂windowHaar) =
      -(∫ x, a x * (jetKernelDir (jetKernelDir φ u) v x * f x) ∂windowHaar) +
      ∫ x, φ x * chartProductDir (jetKernelDir a u) f r v x ∂windowHaar := by
  let b := jetKernelDir a u
  have sb := chartDir_smooth ha u
  have cb : HasCompactSupport b := ca.fderiv_apply ℝ u
  have ma := ha.continuous.memLp_top_of_hasCompactSupport ca windowHaar
  have mb := sb.continuous.memLp_top_of_hasCompactSupport cb windowHaar
  have ag : MemLp (a*g) 2 windowHaar := ma.mul du.1
  have bf : MemLp (b*f) 2 windowHaar := mb.mul hf
  have dφ : MemLp (jetKernelDir φ v) 2 windowHaar := chartDir_L2 hs hc _
  have e := (du.mul_smooth hf ha ca).2 (jetKernelDir φ v) (chartDir_smooth hs v)
    (hc.fderiv_apply ℝ v)
  have z := (dv.mul_smooth hf sb cb).2 φ hs hc
  let X (x : C2) := a x * (jetKernelDir φ v x * g x)
  let Y (x : C2) := (b*f) x * jetKernelDir φ v x
  have ix : Integrable X windowHaar := by
    have ex : X = (a*g) * jetKernelDir φ v := by
      funext x
      simp only [X,Pi.mul_apply]
      ring
    rw [ex]
    exact ag.integrable_mul dφ
  have iy : Integrable Y windowHaar := bf.integrable_mul dφ
  have el : (fun x => (a*f) x * fderiv ℝ (jetKernelDir φ v) x u) =
      fun x => a x * (jetKernelDir (jetKernelDir φ u) v x * f x) := by
    funext x
    rw [chartDir_commute hs u v]
    simp only [jetKernelDir,Pi.mul_apply]
    ring
  have er : (fun x => chartProductDir a f g u x * jetKernelDir φ v x) =
      fun x => X x + Y x := by
    funext x
    simp only [X,Y,chartProductDir,b,jetKernelDir,Pi.mul_apply]
    ring
  rw [el,er,integral_add ix iy] at e
  have zr : (fun x => chartProductDir b f r v x * φ x) =
      fun x => φ x * chartProductDir (jetKernelDir a u) f r v x :=
    funext fun _ => mul_comm _ _
  change (∫ x, Y x ∂windowHaar) = -(∫ x, chartProductDir b f r v x * φ x ∂windowHaar) at z
  rw [zr] at z
  change (∫ x, X x ∂windowHaar) = _
  linarith

def differentiatedMatrix (A : C2 → SystemMatrix) (i : Fin 4) (x : C2) : SystemMatrix :=
  fun k d => jetKernelDir (fun y => A y k d) (tangentBasis i) x

def jetSlice (D : JetIndex → C2 → ℝ) (i : Fin 4) : ChartVector := fun j => D (i,j)

def differentiatedSource (A : C2 → SystemMatrix) (w : ChartVector)
    (D E : JetIndex → C2 → ℝ) (i : Fin 4) : ChartVector :=
  fun k => E (i,k) + chartStrongRow (differentiatedMatrix A i) w D k

theorem chartOrder_productDir {n : ℕ} {a f g : C2 → ℝ} (ha : ContDiff ℝ ∞ a)
    (ca : HasCompactSupport a) (hf : ChartOrder n f) (hg : ChartOrder n g) (v : C2) :
    ChartOrder n (chartProductDir a f g v) :=
  (hg.mul_smooth ha ca).add (hf.mul_smooth (chartDir_smooth ha v) (ca.fderiv_apply ℝ v))

theorem CompactMatrixSystem.correction_order {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K) {n : ℕ}
    {D : JetIndex → C2 → ℝ} (hw : ∀ j, ChartOrder n (w j)) (hd : ∀ d, ChartOrder n (D d))
    (i k : Fin 4) : ChartOrder n (chartStrongRow (differentiatedMatrix A i) w D k) := by
  apply chartOrder_sum
  intro d
  exact chartOrder_productDir (chartDir_smooth (h.smooth_entry k d) (tangentBasis i))
    ((h.compact_entry k d).fderiv_apply ℝ _) (hw d.2) (hd d) _

end Ricci5.Kummer.Forms.IndependentMarking
