import Ricci5.MovingCapFeedback
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The finite-rank moving-moment feedback has a first-order axial divergence
form. In weak form just the L² norm of the unknown is needed. The fibre Hilbert
space may itself be a tensor-valued L² space. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace Ricci5.PeriodMoments
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def insertedMoment (m : Fin 3 → H) (A : PeriodMatrix) (c : ℝ) (qt qzz qz adj : Fin 3 → H) :
    H × H →L[ℝ] H :=
  ((synthesize m).toContinuousLinearMap).comp (feedback A c qt qzz qz adj)

theorem insertedMoment_split (m : Fin 3 → H) (A : PeriodMatrix) (c : ℝ) (qt qzz qz adj : Fin 3 → H)
    (w wz : H) :
    let F := insertedMoment m A c qt qzz qz adj
    (F.comp (ContinuousLinearMap.inl ℝ H H)) w + (F.comp (ContinuousLinearMap.inr ℝ H H)) wz =
      synthesize m (multipliers A (movingRemainder c qt qzz qz adj w wz)) := by
  intro F
  change F (w,0)+F (0,wz)=_
  rw [←map_add,show ((w,0)+(0,wz):H×H)=(w,wz) by simp]
  change synthesize m (feedback A c qt qzz qz adj (w,wz))=_
  rw [feedback_apply]

theorem axial_feedback_integration {A dA : ℝ → H →L[ℝ] H} {u du φ dφ : ℝ → H} {a b : ℝ}
    (ha : ∀ z∈uIcc a b, HasDerivAt A (dA z) z)
    (hu : ∀ z∈uIcc a b, HasDerivAt u (du z) z)
    (ht : ∀ z∈uIcc a b, HasDerivAt φ (dφ z) z)
    (per : ⟪A b (u b),φ b⟫_ℝ=⟪A a (u a),φ a⟫_ℝ)
    (int : IntervalIntegrable (fun z => ⟪A z (u z),dφ z⟫_ℝ + ⟪dA z (u z)+A z (du z),φ z⟫_ℝ) volume a b) :
    ∫ z in a..b, (⟪A z (u z),dφ z⟫_ℝ + ⟪dA z (u z)+A z (du z),φ z⟫_ℝ) = 0 := by
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => ((ha z hz).clm_apply (hu z hz)).inner ℝ (ht z hz)) int
  exact d.trans (sub_eq_zero.mpr per)


/-- The first-order expression produced by the three moment multipliers and
its weak form agree for smooth periodic sections. -/
theorem weak_moment_formula (F : ℝ → H × H →L[ℝ] H)
    (w dw φ dφ : ℝ → H) (dA : ℝ → H →L[ℝ] H) (a b : ℝ)
    (hF : Continuous F) (hdA : Continuous dA) (hdw : Continuous dw) (hdφ : Continuous dφ)
    (hA : ∀ z, HasDerivAt (fun t => (F t).comp (ContinuousLinearMap.inr ℝ H H)) (dA z) z)
    (hw : ∀ z, HasDerivAt w (dw z) z) (hφ : ∀ z, HasDerivAt φ (dφ z) z)
    (per : ⟪(F b) (0,w b),φ b⟫_ℝ=⟪(F a) (0,w a),φ a⟫_ℝ) :
    (∫ z in a..b, ⟪F z (w z,dw z),φ z⟫_ℝ) =
      (∫ z in a..b, ⟪F z (w z,0)-dA z (w z),φ z⟫_ℝ) -
        ∫ z in a..b, ⟪F z (0,w z),dφ z⟫_ℝ := by
  let A z := (F z).comp (ContinuousLinearMap.inr ℝ H H)
  have wc : Continuous w := continuous_iff_continuousAt.mpr fun z => (hw z).continuousAt
  have tc : Continuous φ := continuous_iff_continuousAt.mpr fun z => (hφ z).continuousAt
  have ca : Continuous (fun z => dA z (w z)) := hdA.clm_apply wc
  have cb : Continuous (fun z => F z ((0:H),dw z)) := hF.clm_apply (continuous_const.prodMk hdw)
  have cc : Continuous (fun z => F z ((0:H),w z)) := hF.clm_apply (continuous_const.prodMk wc)
  have cf : Continuous (fun z => F z (w z,(0:H))) := hF.clm_apply (wc.prodMk continuous_const)
  have bd := axial_feedback_integration (A:=A) (fun z _ => hA z) (fun z _ => hw z) (fun z _ => hφ z) per
    (((cc.inner hdφ).add ((ca.add cb).inner tc)).intervalIntegrable a b)
  change (∫ z in a..b, (⟪F z (0,w z),dφ z⟫_ℝ+⟪dA z (w z)+F z (0,dw z),φ z⟫_ℝ))=0 at bd
  rw [intervalIntegral.integral_add ((cc.inner hdφ).intervalIntegrable ..)
    (((ca.add cb).inner tc).intervalIntegrable ..)] at bd
  have split (z : ℝ) : F z (w z,dw z)=F z (w z,0)+F z (0,dw z) := by
    rw [←map_add]; simp
  have left : (∫ z in a..b, ⟪F z (w z,dw z),φ z⟫_ℝ) =
      (∫ z in a..b, ⟪F z (w z,0)-dA z (w z),φ z⟫_ℝ) +
      ∫ z in a..b, ⟪dA z (w z)+F z (0,dw z),φ z⟫_ℝ := by
    rw [←intervalIntegral.integral_add (((cf.sub ca).inner tc).intervalIntegrable ..)
      (((ca.add cb).inner tc).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    rw [split z,inner_add_left,inner_sub_left,inner_add_left]
    ring
  linarith

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)

def multiplyField (A : Lp (H →L[ℝ] H) ⊤ μ) : Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  (ContinuousLinearMap.id ℝ (H →L[ℝ] H)).holderL μ ⊤ 2 2 A

theorem multiplyField_ae (A : Lp (H →L[ℝ] H) ⊤ μ) (u : Lp H 2 μ) :
    multiplyField μ A u =ᵐ[μ] fun z => A z (u z) :=
  (ContinuousLinearMap.id ℝ (H →L[ℝ] H)).coeFn_holder A u

theorem multiplyField_bound (A : Lp (H →L[ℝ] H) ⊤ μ) (u : Lp H 2 μ) :
    ‖multiplyField μ A u‖≤‖A‖*‖u‖ := by
  have est := (ContinuousLinearMap.id ℝ (H →L[ℝ] H)).norm_holder_apply_apply_le (r:=2) A u
  have bd := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=H →L[ℝ] H)
  exact est.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg A) bd) (norm_nonneg u))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- P is the zero-order coefficient after subtracting the axial derivative of A.
The test map d differentiates only the test function. -/
def axialWeakFeedback (val d : V →L[ℝ] Lp H 2 μ) (P A : Lp (H →L[ℝ] H) ⊤ μ) :
    Lp H 2 μ →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V (Lp H 2 μ) ℝ).flip val).comp
    ((innerSL ℝ).comp (multiplyField μ P)) -
  ((ContinuousLinearMap.compL ℝ V (Lp H 2 μ) ℝ).flip d).comp
    ((innerSL ℝ).comp (multiplyField μ A))

theorem axialWeakFeedback_apply (val d : V →L[ℝ] Lp H 2 μ) (P A : Lp (H →L[ℝ] H) ⊤ μ)
    (u : Lp H 2 μ) (φ : V) :
    axialWeakFeedback μ val d P A u φ =
      (∫ z, ⟪P z (u z), val φ z⟫_ℝ ∂μ) - ∫ z, ⟪A z (u z),d φ z⟫_ℝ ∂μ := by
  change ⟪multiplyField μ P u,val φ⟫_ℝ-⟪multiplyField μ A u,d φ⟫_ℝ=_
  rw [L2.inner_def,L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [multiplyField_ae μ P u] with z hz
    rw [hz]
  · apply integral_congr_ae
    filter_upwards [multiplyField_ae μ A u] with z hz
    rw [hz]

theorem axialWeakFeedback_bound (val d : V →L[ℝ] Lp H 2 μ) (P A : Lp (H →L[ℝ] H) ⊤ μ)
    (u : Lp H 2 μ) (φ : V) :
    |axialWeakFeedback μ val d P A u φ|≤(‖P‖*‖val‖+‖A‖*‖d‖)*‖u‖*‖φ‖ := by
  change |⟪multiplyField μ P u,val φ⟫_ℝ-⟪multiplyField μ A u,d φ⟫_ℝ|≤_
  calc
    _ ≤ |⟪multiplyField μ P u,val φ⟫_ℝ| + |⟪multiplyField μ A u,d φ⟫_ℝ| := abs_sub _ _
    _ ≤ (‖P‖*‖u‖)*(‖val‖*‖φ‖)+(‖A‖*‖u‖)*(‖d‖*‖φ‖) := by
      apply add_le_add
      · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (multiplyField_bound μ P u) (val.le_opNorm _) (norm_nonneg _) (by positivity))
      · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (multiplyField_bound μ A u) (d.le_opNorm _) (norm_nonneg _) (by positivity))
    _ = _ := by ring

end Ricci5.PeriodMoments
