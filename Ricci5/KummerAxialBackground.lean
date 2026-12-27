import Ricci5.KummerAxialRicci
import Ricci5.KummerFiveManifold
import Ricci5.KummerExceptionalPeriod

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The axial curvature calculation on the actual interpolated Kummer metric.
The chart order is the order of fiveCoordinates. The varying cutoff scale only
needs to be continuous because a whole neighbourhood of the pole is uncut. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.Axial
open LocalMetric CanonicalForm CapMetric MetricRigidity

def fibrePoint (x : Space5) : C2 := (fiveCoordinates.symm x).1

def fibreVector (v : Fin 4 → ℝ) : C2 := (⟨v 0,v 1⟩,⟨v 2,v 3⟩)

private theorem vector_ne_zero {v : Fin 4 → ℝ} (hv : v ≠ 0) : fibreVector v ≠ 0 := by
  intro h
  apply hv
  have h₁ := congrArg (fun p : C2 => p.1.re) h
  have h₂ := congrArg (fun p : C2 => p.1.im) h
  have h₃ := congrArg (fun p : C2 => p.2.re) h
  have h₄ := congrArg (fun p : C2 => p.2.im) h
  funext i
  fin_cases i <;> assumption

@[simp] theorem fibrePoint_axis (z : ℝ) : fibrePoint (axis z) = 0 := by
  change ((⟨axis z 1,axis z 2⟩,⟨axis z 3,axis z 4⟩) : C2) = 0
  apply Prod.ext <;> apply Complex.ext <;> simp [axis]

private theorem smooth_fibrePoint : ContDiff ℝ 2 fibrePoint :=
  contDiff_fst.comp fiveCoordinates.symm.contDiff

/-- Real part of a Hermitian form in the order Re s, Im s, Re k, Im k. -/
def realMatrix (A : Form) : FibreMatrix :=
  !![A.a,0,A.off.re,-A.off.im;
     0,A.a,A.off.im,A.off.re;
     A.off.re,A.off.im,A.b,0;
     -A.off.im,A.off.re,0,A.b]

theorem realMatrix_quadratic (A : Form) (v : Fin 4 → ℝ) :
    v ⬝ᵥ ((realMatrix A) *ᵥ v) = (matrixPair A (fibreVector v) (fibreVector v)).re := by
  simp [realMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matrixPair, fibreVector,
    Complex.mul_re, Complex.mul_im]
  ring

def fibreMetric (P : ℝ → BackgroundScale) (x : Space5) : FibreMatrix :=
  realMatrix (backgroundMatrix (P (x 0)).a (P (x 0)).S (fibrePoint x))

theorem fibreMetric_positive (P : ℝ → BackgroundScale) (x : Space5) : (fibreMetric P x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v hv
    rw [show star v = v by simp, fibreMetric, realMatrix_quadratic, background_matrix_pair,
      HermitianCoframe.diagonal,Complex.ofReal_re]
    exact energy_positive (capQ_pos (P _).ha (P _).hS _)
      (capD_pos (P _).hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 (P _).small _)
      _ (vector_ne_zero hv)

private theorem block_positive {c : ℝ → ℝ} {H : Space5 → FibreMatrix} {x : Space5}
    (hc : 0 < c (x 0)) (hH : (H x).PosDef) : (block c H x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rfl
    · rfl
    · exact hH.isHermitian.apply _ _
  · intro v hv
    let u := fun i : Fin 4 => v i.succ
    have h₀ : ((block c H x) *ᵥ v) 0 = c (x 0)*v 0 := by
      rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
      simp [block]
    have h₁ (i : Fin 4) : ((block c H x) *ᵥ v) i.succ = (H x *ᵥ u) i := by
      rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
      simp [block,u,Matrix.mulVec,dotProduct]
    rw [show star v=v by simp,dotProduct,Fin.sum_univ_succ,h₀]
    simp only [h₁]
    change 0 < v 0*(c (x 0)*v 0) + u ⬝ᵥ (H x *ᵥ u)
    by_cases hu : u=0
    · have hv0 : v 0≠0 := by
        intro hz
        apply hv
        funext i
        cases i using Fin.cases with
        | zero => exact hz
        | succ i => exact congrFun hu i
      simp [hu]; nlinarith [mul_pos hc (sq_pos_of_ne_zero hv0)]
    · have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hu
      rw [show star u=u by simp] at hp
      exact add_pos_of_nonneg_of_pos (by nlinarith [mul_nonneg hc.le (sq_nonneg (v 0))]) hp

/-- This is the real five-dimensional block metric with the previously
constructed Kummer fibre in an affine exceptional chart. -/
def capBlock (c : ℝ → ℝ) (P : ℝ → BackgroundScale) := block c (fibreMetric P)

theorem capBlock_trace (c : ℝ → ℝ) (P : ℝ → BackgroundScale) (z : ℝ) :
    capBlock c P (axis z) = diagonal (weights (c z) ((P z).a^2)) := by
  have hf : fibreMetric P (axis z) = realMatrix ⟨(P z).a^2,1/(4*(P z).a^2),0⟩ := by
    rw [fibreMetric,axis_zero,fibrePoint_axis,show (0:C2)=(0,0) from rfl,exceptional_matrix _ (P z).hS]
    simp [CapMetric.weight]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [capBlock,block,hf,weights,realMatrix] <;> rfl

private theorem core_regular (P : ℝ → BackgroundScale) (ha : ContDiff ℝ 2 (fun z => (P z).a))
    (hS : Continuous (fun z => (P z).S)) (z : ℝ) (i j : Fin 4) :
    ContDiffAt ℝ 2 (fun x => fibreMetric P x i j) (axis z) := by
  let s := fun x : Space5 => (fibrePoint x).1
  let k := fun x : Space5 => (fibrePoint x).2
  let h := fun x : Space5 => CapMetric.weight (s x)
  let a := fun x : Space5 => (P (x 0)).a
  let Q := fun x : Space5 => Real.sqrt (Complex.normSq (k x)*(h x)^2 + a x^4)
  let C := fun x : Space5 => coefficient (fibrePoint x)
  have hs : ContDiff ℝ 2 s := contDiff_fst.comp smooth_fibrePoint
  have hk : ContDiff ℝ 2 k := contDiff_snd.comp smooth_fibrePoint
  have h₂ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hh : ContDiff ℝ 2 h := (weight_smooth.of_le h₂).comp hs
  have hA : ContDiff ℝ 2 a := ha.comp (contDiff_apply ℝ ℝ 0)
  have hqpos (x : Space5) : 0 < Complex.normSq (k x)*(h x)^2+a x^4 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)) (pow_pos (P _).ha _)
  have hQ : ContDiff ℝ 2 Q :=
    ((((normSq_smooth.of_le h₂).comp hk).mul (hh.pow 2)).add (hA.pow 4)).sqrt
      (fun x => (hqpos x).ne')
  have hC : ContDiff ℝ 2 C :=
    ((contDiff_const.mul hk).mul (Complex.conjCLE.contDiff.comp hs) : _)
  let A := fun x : Space5 => Q x/(h x)^2
  let B := fun x : Space5 => 1/(4*Q x)
  have hA' : ContDiff ℝ 2 A := hQ.div (hh.pow 2) (fun x => pow_ne_zero 2 (CapMetric.weight_pos _).ne')
  have hB : ContDiff ℝ 2 B := contDiff_const.div (contDiff_const.mul hQ)
    (fun x => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hqpos x)).ne')
  have h11 := hA'.add (hB.mul ((normSq_smooth.of_le h₂).comp hC))
  have h22 := hB.mul (hh.pow 2)
  have hOff := (Complex.ofRealCLM.contDiff.comp (hB.mul hh)).mul (Complex.conjCLE.contDiff.comp hC)
  have hRe := Complex.reCLM.contDiff.comp hOff
  have hIm := Complex.imCLM.contDiff.comp hOff
  have hentry : ContDiff ℝ 2 (fun x : Space5 => realMatrix (coframeMatrix (A x) (B x) (h x) (C x)) i j) := by
    fin_cases i <;> fin_cases j <;> first
      | exact h11 | exact h22 | exact hRe | exact hIm | exact hIm.neg | exact contDiff_const
  apply hentry.contDiffAt.congr_of_eventuallyEq
  have hnear : ∀ᶠ x in 𝓝 (axis z), radiusSq (fibrePoint x)<(P (x 0)).S :=
    ((radiusSq_continuous.comp smooth_fibrePoint.continuous).continuousAt.eventually_lt
      (hS.comp (continuous_apply 0)).continuousAt (by simp [radiusSq,(P z).hS]))
  filter_upwards [hnear] with x hx
  have hmodel := Radial.inner_model (P (x 0)).a (P (x 0)).hS hx
  have hq : capQ (P (x 0)).a (P (x 0)).S (fibrePoint x) = Q x := by
    rw [capQ,hmodel.1,radiusSq_square]
  simp only [fibreMetric, backgroundMatrix, CapMetric.matrix,hq,capD,hmodel.2]
  rfl

theorem capBlock_regular {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ z, 0 < c z)
    (P : ℝ → BackgroundScale) (ha : ContDiff ℝ 2 (fun z => (P z).a))
    (hS : Continuous (fun z => (P z).S)) (z : ℝ) : RegularAt (capBlock c P) (axis z) where
  positive := .of_forall fun x => block_positive (hcpos _) (fibreMetric_positive P x)
  smooth i j := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hc.comp (contDiff_apply ℝ ℝ 0)).contDiffAt
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact core_regular P ha hS z _ _

/-- The value is the negative square of the logarithmic derivative of the
actual exceptional area divided by π. -/
theorem capBlock_ricci {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ z, 0 < c z)
    (P : ℝ → BackgroundScale) (ha : ContDiff ℝ 2 (fun z => (P z).a))
    (hS : Continuous (fun z => (P z).S)) (z : ℝ) :
    ricci (capBlock c P) (axis z) 0 0 =
      -(deriv (fun u => (P u).a^2) z / (P z).a^2)^2 :=
  ricci_axis (hc.differentiable (by decide)) ((ha.pow 2).differentiable (by decide))
    (fun u => sq_pos_of_pos (P u).ha) (capBlock_regular hc hcpos P ha hS) (capBlock_trace c P) z

end Ricci5.Kummer.Axial
