import Ricci5.KummerBackgroundCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Sesquilinear pairings for the interpolated metric. Polarization identifies
the pairings from their real quadratic energies, which have already been
compared on the overlaps. -/
noncomputable section
open Set Function
namespace Ricci5.Kummer.CapMetric
open CanonicalForm MetricRigidity

structure HermitianCoframe where
  first : C2 →ₗ[ℂ] ℂ
  second : C2 →ₗ[ℂ] ℂ
  A : ℝ
  B : ℝ

def HermitianCoframe.pair (H : HermitianCoframe) (v w : C2) : ℂ :=
  (H.A : ℂ)*star (H.first v)*H.first w+(H.B : ℂ)*star (H.second v)*H.second w

def HermitianCoframe.square (H : HermitianCoframe) (v : C2) : ℝ :=
  H.A*Complex.normSq (H.first v)+H.B*Complex.normSq (H.second v)

theorem HermitianCoframe.diagonal (H : HermitianCoframe) (v : C2) : H.pair v v=(H.square v : ℂ) := by
  simp only [pair,square,Complex.ofReal_add,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  change _=(H.A : ℂ)*(star (H.first v)*H.first v)+(H.B : ℂ)*(star (H.second v)*H.second v)
  ring

theorem HermitianCoframe.add_right (H : HermitianCoframe) (u v w : C2) :
    H.pair u (v+w)=H.pair u v+H.pair u w := by
  simp only [pair,map_add]; ring

theorem HermitianCoframe.smul_right (H : HermitianCoframe) (r : ℂ) (u v : C2) :
    H.pair u (r • v)=r*H.pair u v := by
  simp only [pair,map_smul,smul_eq_mul]; ring

theorem HermitianCoframe.hermitian (H : HermitianCoframe) (v w : C2) :
    star (H.pair v w)=H.pair w v := by
  simp only [pair,star_add,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
  ring

/-- Four evaluations of the squared length recover the full complex pairing. -/
theorem HermitianCoframe.polarization (H : HermitianCoframe) (v w : C2) :
    4*H.pair v w =
      (H.square (v+w) : ℂ)-H.square (v-w)+Complex.I*((H.square (v-Complex.I • w):ℂ)-H.square (v+Complex.I • w)) := by
  simp only [←H.diagonal,pair,map_add,map_sub,map_smul,smul_eq_mul,star_add,star_mul,star_sub,Complex.star_def,
    Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

def verticalLinear (p : C2) : C2 →ₗ[ℂ] ℂ :=
  (weight p.1 : ℂ) • LinearMap.snd ℂ ℂ ℂ + coefficient p • LinearMap.fst ℂ ℂ ℂ

def euclideanFrame : HermitianCoframe := ⟨LinearMap.fst ℂ ℂ ℂ,LinearMap.snd ℂ ℂ ℂ,1,1⟩
def metricFrame (a S : ℝ) (p : C2) : HermitianCoframe where
  first := LinearMap.fst ℂ ℂ ℂ
  second := verticalLinear p
  A := capQ a S p/(weight p.1)^2
  B := capD a S p/(4*capQ a S p)

def chartFrame (a S : ℝ) : ChartIndex → C2 → HermitianCoframe
  | .window _ => fun _ => euclideanFrame
  | .cap _ _ => metricFrame a S

theorem chartFrame_square (a S : ℝ) (i : ChartIndex) (p v : C2) :
    (chartFrame a S i p).square v=i.background a S p v := by
  cases i
  · simp [chartFrame,euclideanFrame,HermitianCoframe.square,ChartIndex.background,flatNorm]
  · rfl

def matrixPair (A : Form) (v w : C2) : ℂ :=
  star v.1*((A.a:ℂ)*w.1+A.off*w.2)+star v.2*(star A.off*w.1+(A.b:ℂ)*w.2)

theorem background_matrix_pair (a S : ℝ) (p v w : C2) :
    matrixPair (backgroundMatrix a S p) v w=(metricFrame a S p).pair v w := by
  change star v.1*(_*w.1+_*w.2)+star v.2*(star _*w.1+_*w.2)=
    _*star v.1*w.1+_*star (vertical p v)*vertical p w
  simp only [metricFrame,backgroundMatrix,matrix,coframeMatrix,vertical,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.normSq_eq_conj_mul_self,star_add,star_mul,Complex.star_def,Complex.conj_ofReal,
    Complex.conj_conj]
  ring

theorem flatNorm_positive {v : C2} (hv : v≠0) : 0<flatNorm v := by
  by_cases h : v.1=0
  · have h₂ : v.2≠0 := fun e => hv (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h₂)
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)

theorem energy_positive {Q D : ℝ} (hQ : 0<Q) (hD : 0<D) (p : C2) {v : C2} (hv : v≠0) :
    0<energy Q D p v := by
  have hA := div_pos hQ (sq_pos_of_pos (weight_pos p.1))
  have hB := div_pos hD (mul_pos (by norm_num : 0<(4:ℝ)) hQ)
  by_cases h : v.1=0
  · have h₂ : v.2≠0 := fun e => hv (Prod.ext h e)
    have hvert : vertical p v≠0 := by
      rw [vertical,h,mul_zero,add_zero]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (weight_pos p.1).ne') h₂
    exact add_pos_of_nonneg_of_pos (mul_nonneg hA.le (Complex.normSq_nonneg _)) (mul_pos hB (Complex.normSq_pos.mpr hvert))
  · exact add_pos_of_pos_of_nonneg (mul_pos hA (Complex.normSq_pos.mpr h)) (mul_nonneg hB.le (Complex.normSq_nonneg _))

theorem chart_positive {a S M : ℝ} (ha : 0<a) (hS : 0<S) (hm : 0≤M) (hb : ∀ u, |deriv Radial.cutoff u|≤M)
    (hscale : a^4*M<2*S^2) (i : ChartIndex) (p : C2) {v : C2} (hv : v≠0) :
    (0 : ℝ) < ChartIndex.background a S i p v := by
  cases i
  · exact flatNorm_positive hv
  · exact energy_positive (capQ_pos ha hS p) (capD_pos hS hm hb hscale p) p hv

theorem chart_pair_smooth {a S : ℝ} (ha : 0<a) (hS : 0<S) (i : ChartIndex) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : C2 × C2 × C2 => (chartFrame a S i q.1).pair q.2.1 q.2.2) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hr : ContDiff ℝ (⊤ : ℕ∞) ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  cases i
  · change ContDiff ℝ _ (fun q : C2 × C2 × C2 =>
      (1:ℂ)*star q.2.1.1*q.2.2.1+(1:ℂ)*star q.2.1.2*q.2.2.2)
    fun_prop
  · change ContDiff ℝ _ (fun q : C2 × C2 × C2 =>
      ((capQ a S q.1/(weight q.1.1)^2 : ℝ):ℂ)*star q.2.1.1*q.2.2.1+
      ((capD a S q.1/(4*capQ a S q.1) : ℝ):ℂ)*star (vertical q.1 q.2.1)*vertical q.1 q.2.2)
    have hq := capQ_smooth ha hS
    have hd := capD_smooth a hS
    unfold vertical coefficient
    fun_prop (disch := first | exact fun _ => pow_ne_zero 2 (weight_pos _).ne' |
      exact fun _ => mul_ne_zero (by norm_num : (4:ℝ)≠0) (capQ_pos ha hS _).ne')

end Ricci5.Kummer.CapMetric
