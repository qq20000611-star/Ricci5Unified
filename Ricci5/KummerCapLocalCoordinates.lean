import Ricci5.KummerWeightedInterior
import Ricci5.KummerChartTailCompactness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local coordinates used to turn the interior estimate on a fixed real
cube back into an estimate for the actual complex cap coefficients. -/
noncomputable section
open Set Filter Topology Metric Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric HodgeAffine FibreWeight Schauder ChartCompactness

def unphysical (z : C2) : E := ![z.1.re,z.1.im,z.2.re/2,z.2.im/2]

theorem physical_unphysical (z : C2) : ComplexChart.physical (unphysical z)=z := by
  change ((z.1.re:ℂ)+Complex.I*(z.1.im:ℂ),
    (((z.2.re/2:ℝ):ℂ)+Complex.I*((z.2.im/2:ℝ):ℂ))+(((z.2.re/2:ℝ):ℂ)+Complex.I*((z.2.im/2:ℝ):ℂ)))=z
  apply Prod.ext <;> apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

def centeredCoordinates (p z : C2) := unphysical (CenteredCap.back p (z-p))

theorem centered_coordinates_continuous (p : C2) : Continuous (centeredCoordinates p) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [centeredCoordinates,unphysical,CenteredCap.back,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons] <;> fun_prop

theorem centered_coordinates_zero (p : C2) : centeredCoordinates p p=0 := by
  funext j; fin_cases j <;> simp [centeredCoordinates,unphysical,CenteredCap.back]

theorem locate_coordinates (p z : C2) : CenteredCap.location p (centeredCoordinates p z)=z := by
  simp only [CenteredCap.location,centeredCoordinates,physical_unphysical,CenteredCap.point,CenteredCap.tangent_back]
  simp

def unpack (x : E) : C2 := (⟨x 0,-x 1⟩,⟨x 2/2,-x 3/2⟩)

def recoverCovector (p : C2) (x : E) : C2 :=
  let A:=(CenteredCap.gain p:ℂ)
  let z:=unpack x
  ((z.1-CenteredCap.tilt p*A*(A*z.2))/A,A*z.2)

theorem recover_continuous (p : C2) : Continuous (recoverCovector p) := by
  have ev (j : I) : Continuous (fun x : E => x j) := continuous_apply j
  have H : Continuous unpack := by
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((ev 0).prodMk (ev 1).neg)).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp (((ev 2).div_const 2).prodMk ((ev 3).neg.div_const 2)))
  unfold recoverCovector
  exact (((continuous_fst.comp H).sub (continuous_const.mul (continuous_const.mul (continuous_snd.comp H)))).div_const _).prodMk
    (continuous_const.mul (continuous_snd.comp H))

theorem recover_zero (p : C2) : recoverCovector p 0=0 := by simp [recoverCovector,unpack,Complex.ext_iff]

theorem recover_difference (p : C2) (w : C2 → C2) (x : E) :
    recoverCovector p (fun j => ComplexChart.realForm (CenteredCap.pullForm p w) j x-
      ComplexChart.realForm (CenteredCap.pullForm p w) j 0)=w (CenteredCap.location p x)-w p := by
  let f:=ComplexChart.realForm (CenteredCap.pullForm p w)
  let v:=w (CenteredCap.location p x)
  let v₀:=w p
  let D:=(CenteredCap.adapted p).dual
  have at0 : CenteredCap.location p 0=p := by simp [CenteredCap.location,CenteredCap.point]
  have pack (y : E) : (fun j => f j y)=
      ![(D (w (CenteredCap.location p y))).1.re,-(D (w (CenteredCap.location p y))).1.im,
        (D (w (CenteredCap.location p y))).2.re+(D (w (CenteredCap.location p y))).2.re,
        -((D (w (CenteredCap.location p y))).2.im+(D (w (CenteredCap.location p y))).2.im)] := by
    funext j; fin_cases j <;> rfl
  have eqn : unpack (fun j => f j x-f j 0)=D (v-v₀) := by
    rw [map_sub]
    apply Prod.ext <;> apply Complex.ext <;>
      simp [unpack,congrFun (pack x),congrFun (pack 0),at0,v,v₀] <;> ring
  change recoverCovector p (fun j => f j x-f j 0)=v-v₀
  rw [recoverCovector,eqn]
  have hn : (CenteredCap.gain p:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (CenteredCap.gain_pos p).ne'
  dsimp only [D]
  rw [Frame.dual_apply]
  apply Prod.ext <;> simp [CenteredCap.adapted,hn]

theorem scalar_derivative_bound (L : E →L[ℝ] ℝ) {B : ℝ} (hp : 0≤B) (h : ∀ i, |L (Pi.single i 1)|≤B) :
    ‖L‖≤4*B := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have eqn : x=∑ i, x i • (Pi.single i 1:E) := by funext j; simp [Finset.sum_apply,Pi.single_apply]
  have H : L x=∑ i, x i*L (Pi.single i 1) := by conv_lhs => rw [eqn,map_sum]; simp
  rw [Real.norm_eq_abs,H]
  calc
    _ ≤ ∑ i, |x i*L (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, ‖x‖*B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm x i) (h i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Integrate the first-derivative bound along the segment in the inner cube. -/
theorem cube_difference {f : I → E → ℝ} {r α A : ℝ} (hr : 0<r) (hA : 0≤A)
    (hd : ∀ j x, x∈closedBall 0 (r/2) → DifferentiableAt ℝ (f j) x)
    (est : ∀ j i,ScaledBounds (chartGrad f j i) (closedBall 0 (r/2)) r α A) {x : E} (hx : x∈closedBall 0 (r/2)) :
    ‖fun j => f j x-f j 0‖≤(4*(A/r))*‖x‖ := by
  have hp : 0≤A/r := div_nonneg hA hr.le
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg x))).mpr
  intro j
  have bound (y : E) (hy : y∈closedBall 0 (r/2)) : ‖fderiv ℝ (f j) y‖≤4*(A/r) :=
    scalar_derivative_bound _ hp fun i => (le_div_iff₀ hr).mpr (by
      simpa [chartGrad,LocalMetric.partialDeriv,mul_comm r] using (est j i).1 y hy)
  simpa using (convex_closedBall (0:E) (r/2)).norm_image_sub_le_of_norm_fderiv_le (hd j) bound
    (mem_closedBall_self (half_pos hr).le) hx

end Ricci5.Kummer.Concentration
