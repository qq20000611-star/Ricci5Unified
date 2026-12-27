import Ricci5.KummerCohomologyNormalization
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A joint smooth local inverse for the actual trace-free quadratic wedge
equation. Its independent variables are the deviation of the background
Gram matrix from the identity and the prescribed trace-free source. -/
noncomputable section
open Matrix Filter Set
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
namespace Ricci5.Kummer.Forms.Gram.Nonlinear

abbrev Mat := TripleMatrix
abbrev Pair := Mat×Mat

def tracePart : Mat →L[ℝ] Mat :=
  (LinearMap.id - (Matrix.traceLinearMap (Fin 3) ℝ ℝ).smulRight ((1/3:ℝ) • (1:Mat))).toContinuousLinearMap

theorem tracePart_apply (A : Mat) : tracePart A=A-(A.trace/3) • 1 := by
  change A-A.trace • ((1/3:ℝ) • (1:Mat))=_
  rw [smul_smul,show A.trace*(1/3)=A.trace/3 by ring]

theorem tracePart_eq (A : Mat) : tracePart A=tracefree A := by
  rw [tracePart_apply]
  ext i j
  by_cases h : i=j <;> simp [tracefree,h]

theorem tracePart_trace (A : Mat) : (tracePart A).trace=0 := by
  rw [tracePart_apply,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
  simp

def higher (D A : Mat) := D*A+A*D+A*A+A*D*A

def equation (x : Pair) : Pair := (x.1,x.2+(1/2:ℝ) • tracePart (higher x.1 x.2))

@[simp] theorem equation_zero : equation 0=0 := by simp [equation,higher]

private theorem smooth_equation : ContDiff ℝ (⊤ : ℕ∞) equation := by
  unfold equation higher
  fun_prop

private theorem derivative_zero : HasFDerivAt equation
    (ContinuousLinearEquiv.refl ℝ Pair : Pair →L[ℝ] Pair) 0 := by
  have ha := hasFDerivAt_fst (𝕜:=ℝ) (p:=(0:Pair))
  have hb := hasFDerivAt_snd (𝕜:=ℝ) (p:=(0:Pair))
  have h (u v : Pair → Mat) (u' v' : Pair →L[ℝ] Mat)
      (hu : HasFDerivAt u u' 0) (hv : HasFDerivAt v v' 0) (h₁ : u 0=0) (h₂ : v 0=0) :
      HasFDerivAt (fun x => u x*v x) (0 : Pair →L[ℝ] Mat) 0 := by
    simpa [h₁,h₂] using! hu.mul' hv
  have ab := h _ _ _ _ ha hb rfl rfl
  have ba := h _ _ _ _ hb ha rfl rfl
  have bb := h _ _ _ _ hb hb rfl rfl
  have bab := h _ _ _ _ ba hb (by simp) rfl
  have H : HasFDerivAt (fun x : Pair => higher x.1 x.2) (0 : Pair →L[ℝ] Mat) 0 := by
    simpa [higher] using! ((ab.add ba).add bb).add bab
  have K : HasFDerivAt (fun x : Pair => (1/2:ℝ) • tracePart (higher x.1 x.2)) (0 : Pair →L[ℝ] Mat) 0 := by
    simpa using! (tracePart.hasFDerivAt.comp 0 H).const_smul (1/2:ℝ)
  convert! ha.prodMk (hb.add K) using 1
  all_goals first | rfl | (ext v <;> simp)

private def identityEquiv := ContinuousLinearEquiv.refl ℝ Pair

private def inverseMap : Pair → Pair :=
  smooth_equation.contDiffAt.localInverse (f':=identityEquiv) derivative_zero (by simp)

@[simp] theorem inverse_zero : inverseMap 0=0 := by
  simpa [inverseMap] using! smooth_equation.contDiffAt.localInverse_apply_image
    (f':=identityEquiv) derivative_zero (by simp)

theorem smooth_inverse : ContDiffAt ℝ (⊤ : ℕ∞) inverseMap 0 := by
  simpa only [equation_zero] using!
    smooth_equation.contDiffAt.to_localInverse (f':=identityEquiv) derivative_zero (by simp)

theorem right_inverse : ∀ᶠ y in 𝓝 (0:Pair), equation (inverseMap y)=y := by
  simpa only [equation_zero] using!
    (smooth_equation.contDiffAt.hasStrictFDerivAt' (f':=identityEquiv.toContinuousLinearMap)
      derivative_zero (by simp)).eventually_right_inverse (f':=identityEquiv)

theorem left_inverse : ∀ᶠ x in 𝓝 (0:Pair), inverseMap (equation x)=x :=
  (smooth_equation.contDiffAt.hasStrictFDerivAt' derivative_zero (by simp)).eventually_left_inverse
    (f':=identityEquiv)

/-- Solve on the half-source scale, so that the linearized map is the identity. -/
def correction (D S : Mat) := (inverseMap (D,(1/2:ℝ) • S)).2

theorem smooth_correction : ContDiffAt ℝ (⊤ : ℕ∞)
    (fun x : Pair => correction x.1 x.2) 0 := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pair => (x.1,(1/2:ℝ) • x.2)) := by fun_prop
  have hi : ContDiffAt ℝ (⊤ : ℕ∞) inverseMap ((0:Pair).1,(1/2:ℝ) • (0:Pair).2) := by
    simpa only [Prod.fst_zero,Prod.snd_zero,smul_zero] using! smooth_inverse
  exact (hi.comp (0:Pair) h.contDiffAt).snd

theorem correction_zero : correction 0 0=0 := by
  unfold correction
  rw [smul_zero,show ((0:Mat),(0:Mat))=(0:Pair) from rfl,inverse_zero]
  rfl

private theorem polynomial_identity (D A : Mat) :
    (1+A)*(1+D)*(1+A)=1+D+(A+A)+higher D A := by
  unfold higher
  noncomm_ring

theorem correction_equation : ∀ᶠ x : Pair in 𝓝 0, let A := correction x.1 x.2
    A+A+tracePart (higher x.1 A)=x.2 := by
  have hh : Tendsto (fun x : Pair => (x.1,(1/2:ℝ) • x.2)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : Pair => (x.1,(1/2:ℝ) • x.2)) := by fun_prop
    simpa only [Prod.fst_zero,Prod.snd_zero,smul_zero] using! (h.continuousAt (x:=(0:Pair))).tendsto
  filter_upwards [hh.eventually right_inverse] with x hx
  have hD := congrArg Prod.fst hx
  have hA := congrArg Prod.snd hx
  change (inverseMap (x.1,(1/2:ℝ) • x.2)).1=x.1 at hD
  change correction x.1 x.2+(1/2:ℝ) • tracePart
    (higher (inverseMap (x.1,(1/2:ℝ) • x.2)).1 (correction x.1 x.2))=(1/2:ℝ) • x.2 at hA
  rw [hD] at hA
  ext i j
  have h := congrFun (congrFun hA i) j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h ⊢
  linarith

/-- For trace-free input, the solution has zero trace and satisfies the full nonlinear equation. -/
theorem corrected_tracefree : ∀ᶠ x : Pair in 𝓝 0, ∀ K : Mat,
    x.2= -tracePart (1+x.1+K) →
    tracePart ((1+correction x.1 x.2)*(1+x.1)*(1+correction x.1 x.2)+K)=0 := by
  filter_upwards [correction_equation] with x hx K hK
  let A := correction x.1 x.2
  change A+A+tracePart (higher x.1 A)=x.2 at hx
  have ht := congrArg Matrix.trace hx
  simp only [Matrix.trace_add,tracePart_trace,hK,Matrix.trace_neg,neg_zero,add_zero] at ht
  have hA : tracePart A=A := by simp [tracePart_apply,show A.trace=0 by linarith]
  change tracePart ((1+A)*(1+x.1)*(1+A)+K)=0
  rw [polynomial_identity]
  have hr : (1+x.1+(A+A)+higher x.1 A)+K=(1+x.1+K)+(A+A)+higher x.1 A := by abel
  rw [hr,map_add,map_add (f:=tracePart) (1+x.1+K) (A+A),map_add (f:=tracePart) A A,hA]
  calc
    _ = tracePart (1+x.1+K)+(A+A+tracePart (higher x.1 A)) := by abel
    _ = 0 := by rw [hx,hK,add_neg_cancel]

def transposeMap : Mat →L[ℝ] Mat :=
  (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap

private def bothTranspose (x : Pair) : Pair := (transposeMap x.1,transposeMap x.2)

private theorem tracePart_transpose (A : Mat) : tracePart A.transpose=(tracePart A).transpose := by
  simp [tracePart_apply,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one]

private theorem commute_transpose (x : Pair) : equation (bothTranspose x)=bothTranspose (equation x) := by
  apply Prod.ext
  · rfl
  change x.2.transpose+(1/2:ℝ) • tracePart (higher x.1.transpose x.2.transpose)=
    (x.2+(1/2:ℝ) • tracePart (higher x.1 x.2)).transpose
  have h : higher x.1.transpose x.2.transpose=(higher x.1 x.2).transpose := by
    simp only [higher,Matrix.transpose_add,Matrix.transpose_mul,Matrix.mul_assoc]
    abel
  rw [h,tracePart_transpose,Matrix.transpose_add,Matrix.transpose_smul]

theorem correction_symmetric : ∀ᶠ x : Pair in 𝓝 0, x.1.IsSymm → x.2.IsSymm →
    (correction x.1 x.2).IsSymm := by
  have continuous_tr : Continuous bothTranspose :=
    (transposeMap.continuous.comp continuous_fst).prodMk (transposeMap.continuous.comp continuous_snd)
  have tr₀ : bothTranspose 0=0 := by simp [bothTranspose]
  have trim : Tendsto (fun x : Pair => (x.1,(1/2:ℝ) • x.2)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : Pair => (x.1,(1/2:ℝ) • x.2)) := by fun_prop
    simpa only [Prod.fst_zero,Prod.snd_zero,smul_zero] using! h.continuousAt (x:=(0:Pair)) |>.tendsto
  have inv₀ : Tendsto inverseMap (𝓝 0) (𝓝 0) := by
    simpa only [inverse_zero] using! smooth_inverse.continuousAt.tendsto
  have htr := (show Tendsto bothTranspose (𝓝 0) (𝓝 0) by
    simpa only [tr₀] using! continuous_tr.continuousAt (x:=(0:Pair)) |>.tendsto).comp (inv₀.comp trim)
  filter_upwards [trim.eventually right_inverse,htr.eventually left_inverse] with x hr hl hD hS
  let y : Pair := (x.1,(1/2:ℝ) • x.2)
  have hy : bothTranspose y=y := by
    apply Prod.ext
    · exact hD.eq
    · exact (hS.smul (1/2:ℝ)).eq
  change inverseMap (equation (bothTranspose (inverseMap y)))=bothTranspose (inverseMap y) at hl
  rw [commute_transpose,hr,hy] at hl
  exact (congrArg Prod.snd hl).symm

/-- In orthonormal anti-self-dual coordinates the negative wedge
contribution is minus the ordinary Gram matrix of the three rows. -/
def source (D B : Mat) := -tracePart (1+D-B*B.transpose)
def selfDualCorrection (D B : Mat) := correction D (source D B)

private theorem source_zero : source 0 0=0 := by simp [source,tracePart_apply]

private theorem source_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pair => source x.1 x.2) := by
  change ContDiff ℝ _ (fun x : Pair => -tracePart (1+x.1-x.2*transposeMap x.2))
  fun_prop

private theorem to_source : Tendsto (fun x : Pair => (x.1,source x.1 x.2)) (𝓝 0) (𝓝 0) := by
  simpa only [Prod.fst_zero,Prod.snd_zero,source_zero] using!
    (continuous_fst.prodMk source_smooth.continuous).continuousAt (x:=(0:Pair)) |>.tendsto

theorem selfDual_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Pair => selfDualCorrection x.1 x.2) 0 := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Pair => correction x.1 x.2)
      ((0:Pair).1,source (0:Pair).1 (0:Pair).2) := by
    simpa only [Prod.fst_zero,Prod.snd_zero,source_zero] using! smooth_correction
  change ContDiffAt ℝ _ ((fun x : Pair => correction x.1 x.2) ∘ (fun x : Pair => (x.1,source x.1 x.2))) 0
  exact h.comp (0:Pair) ((contDiff_fst.prodMk source_smooth).contDiffAt)

@[simp] theorem selfDual_zero : selfDualCorrection 0 0=0 := by rw [selfDualCorrection,source_zero,correction_zero]

/-- This is the full wedge polynomial with transpose and the quadratic
anti-self-dual term, for every small symmetric background and every small
anti-self-dual input. -/
theorem full_wedge : ∀ᶠ x : Pair in 𝓝 0, x.1.IsSymm →
    let A := selfDualCorrection x.1 x.2
    A.IsSymm ∧ A.trace=0 ∧ tracefree ((1+A)*(1+x.1)*(1+A).transpose-x.2*x.2.transpose)=0 := by
  filter_upwards [to_source.eventually corrected_tracefree,to_source.eventually correction_symmetric,
    to_source.eventually correction_equation] with x hf hs he hD
  have hK : (x.2*x.2.transpose).IsSymm := by simp [Matrix.IsSymm,Matrix.transpose_mul]
  have hS : (source x.1 x.2).IsSymm := by
    unfold source Matrix.IsSymm
    simp only [Matrix.transpose_neg,←tracePart_transpose,Matrix.transpose_sub,Matrix.transpose_add,
      Matrix.transpose_one,hD.eq,hK.eq]
  let A := selfDualCorrection x.1 x.2
  have hA : A.IsSymm := hs hD hS
  have ht := congrArg Matrix.trace he
  change (A+A+tracePart (higher x.1 A)).trace=(source x.1 x.2).trace at ht
  simp only [Matrix.trace_add,tracePart_trace,source,Matrix.trace_neg,neg_zero,add_zero] at ht
  refine ⟨hA,by linarith,?_⟩
  rw [←tracePart_eq,Matrix.transpose_add,Matrix.transpose_one,hA.eq,sub_eq_add_neg]
  exact hf (-(x.2*x.2.transpose)) (by simp [source,sub_eq_add_neg])

private theorem source_difference (D B C : Mat) :
    source D B-source D C=tracePart ((B-C)*B.transpose+C*(B-C).transpose) := by
  unfold source
  rw [neg_sub_neg,←map_sub]
  congr 1
  rw [Matrix.transpose_sub]
  noncomm_ring

/-- The Lipschitz factor in the anti-self-dual variable vanishes linearly
with its size. One constant and one neighborhood work for all backgrounds
and all nine component values in that neighborhood. -/
theorem quadratic_difference :
    ∃ (r K : ℝ), 0<r ∧ 0≤K ∧ ∀ D B C : Mat, ‖(D,B)‖<r → ‖(D,C)‖<r →
      ‖selfDualCorrection D B-selfDualCorrection D C‖ ≤ K*(‖B‖+‖C‖)*‖B-C‖ := by
  obtain ⟨k,U,hU,hlip⟩ := (smooth_correction.of_le (by simp : (1 : WithTop ℕ∞)≤(⊤ : ℕ∞))).exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (to_source.eventually hU)
  refine ⟨r,(k:ℝ)*‖tracePart‖*‖transposeMap‖,hr,by positivity,?_⟩
  intro D B C hB hC
  have mem (V : Mat) (hV : ‖(D,V)‖<r) : (D,source D V)∈U := hs (mem_ball_zero_iff.mpr hV)
  have est := hlip.dist_le_mul _ (mem B hB) _ (mem C hC)
  have geom : dist (D,source D B) (D,source D C)=‖source D B-source D C‖ := by
    simp [dist_eq_norm]
  rw [geom,dist_eq_norm] at est
  change ‖selfDualCorrection D B-selfDualCorrection D C‖≤(k:ℝ)*‖source D B-source D C‖ at est
  have tr (A : Mat) : ‖A.transpose‖≤‖transposeMap‖*‖A‖ := transposeMap.le_opNorm A
  have err : ‖(B-C)*B.transpose+C*(B-C).transpose‖≤‖transposeMap‖*(‖B‖+‖C‖)*‖B-C‖ := by
    calc
      _ ≤ ‖(B-C)*B.transpose‖+‖C*(B-C).transpose‖ := norm_add_le _ _
      _ ≤ ‖B-C‖*‖B.transpose‖+‖C‖*‖(B-C).transpose‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
      _ ≤ ‖B-C‖*(‖transposeMap‖*‖B‖)+‖C‖*(‖transposeMap‖*‖B-C‖) := by gcongr <;> apply tr
      _ = _ := by ring
  calc
    _ ≤ (k:ℝ)*‖source D B-source D C‖ := est
    _ ≤ (k:ℝ)*(‖tracePart‖*(‖transposeMap‖*(‖B‖+‖C‖)*‖B-C‖)) := by
      rw [source_difference]
      exact mul_le_mul_of_nonneg_left ((tracePart.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left err (norm_nonneg _))) k.coe_nonneg
    _ = _ := by ring

end Ricci5.Kummer.Forms.Gram.Nonlinear
