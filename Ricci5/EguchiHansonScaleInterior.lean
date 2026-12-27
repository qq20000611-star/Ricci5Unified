import Ricci5.EguchiHansonBoltInterior
import Ricci5.EguchiHansonHodgeScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform estimates for the actual family indexed by the cap parameter.
The conclusion measures the pulled-back form in the normalized coordinates.
The right hand side measures the original Hodge operator at physical points. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.Bolt
open CanonicalForm Wirtinger ChartCompactness CapHodgeScale

def physicalResidual (a : ℝ) (ha : 0<a) (w : C2 → C2) (k : I) (x : E) : ℝ :=
  let p := linear a (ComplexChart.physical x)
  ComplexChart.realOutput (hodgeRows (fun i b => (EHMaximum.inverse a ha i b).val p) (fderiv ℝ w p)) k

theorem residual_scale {a : ℝ} (ha : 0<a) {w : C2 → C2} (k : I) {x : E}
    (hw : DifferentiableAt ℝ w (linear a (ComplexChart.physical x))) :
    residual (pull a w) k x=a^2*physicalResidual a ha w k x := by
  have smul_output (t : ℝ) (v : C2) : ComplexChart.realOutput (t • v) k=t*ComplexChart.realOutput v k := by
    fin_cases k <;> simp [ComplexChart.realOutput,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring
  simp only [residual,physicalResidual,unitInverse,pull_derivative hw,rows_scale ha,smul_output]

/-- The radius and constant precede every choice of cap size, center, and
local one-form. J is measured on the *physical* rows composed with the chart,
in the normalized x variables; their factor a² appears in the conclusion. -/
theorem scale_interior {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ (a : ℝ) (hpos : 0<a) (Ω : Set C2) (o : E) (w : C2 → C2) {R U J : ℝ},
      0<R → dist o 0+R≤r → 0≤U → 0≤J → IsOpen Ω →
      (∀ x∈closedBall o R, linear a (ComplexChart.physical x)∈Ω) → ContDiffOn ℝ (⊤ : ℕ∞) w Ω →
      (∀ j x, x∈closedBall o R → |ComplexChart.realForm (pull a w) j x|≤U) →
      (∀ k, HolderOn (physicalResidual a hpos w k) (closedBall o R) α J) →
      ∀ j i, ScaledBounds (chartGrad (ComplexChart.realForm (pull a w)) j i) (closedBall o (R/2)) R α
        (C*(U+R^(1+α)*(a^2*J))) := by
  obtain ⟨r,C,hr,hC,H⟩ := interior ha ha'
  refine ⟨r,C,hr,hC,?_⟩
  intro a hpos Ω o w R U J hR hfit hU hJ ho inc hw hu hj
  apply H (linear a ⁻¹' Ω) o (pull a w) hR hfit hU (mul_nonneg (sq_nonneg a) hJ)
    (ho.preimage (linear a).continuous) (fun x hx => inc x hx) (pull_smoothOn hw a) hu
  intro k p hp q hq
  have diff (x : E) (hx : x∈closedBall o R) : DifferentiableAt ℝ w (linear a (ComplexChart.physical x)) :=
    ((hw _ (inc x hx)).contDiffAt (ho.mem_nhds (inc x hx))).differentiableAt (by simp)
  rw [residual_scale hpos k (diff p hp), residual_scale hpos k (diff q hq),←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg a),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hj k p hp q hq) (sq_nonneg a)

theorem physical_residual_smooth {a : ℝ} (ha : 0<a) (w : Vec) (k : I) (x : E) :
    physicalResidual a ha (ChartCompactness.coordinates w) k x = ComplexChart.realOutput
      ((curl w).val (linear a (ComplexChart.physical x)),
       (Wirtinger.gauge (EHMaximum.inverse a ha) w).val (linear a (ComplexChart.physical x))) k := by
  exact congrArg (fun v => ComplexChart.realOutput v k)
    (hodgeRows_smooth (EHMaximum.inverse a ha) w (linear a (ComplexChart.physical x)))

theorem physical_harmonic_residual {a : ℝ} {ha : 0<a} {w : Vec} (h : EHMaximum.HodgeEquations a ha w)
    (k : I) (x : E) : physicalResidual a ha (ChartCompactness.coordinates w) k x=0 := by
  obtain ⟨hc,hg⟩ := EHMaximum.hodge_complex h
  rw [physical_residual_smooth,hc,hg]
  fin_cases k <;> norm_num [ComplexChart.realOutput,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

/-- The local form κ̄ dκ on the affine line-bundle chart. -/
def fibreExample : Vec := ![0,cj (coord 1)]
private theorem fibreExample_gauge (H : Mat) (p : C2) :
    (Wirtinger.gauge H fibreExample).val p=(H 1 1).val p := by
  simp [Wirtinger.gauge,Fin.sum_univ_two,fibreExample,W_cj,Z_coord]
private theorem fibreExample_curl : curl fibreExample=0 := by simp [curl,fibreExample,W_cj,B_coord,cj_zero]

private theorem example_physical {a : ℝ} (ha : 0<a) : physicalResidual a ha (ChartCompactness.coordinates fibreExample) 0 0=8*a^2 := by
  have hu : (EHMaximum.inverse 1 (by norm_num) 1 1).val 0=2 :=
    congrFun (congrFun inverse_bolt 1) 1
  have e := inverse_dilate ha (0:C2) 1 1
  rw [map_zero,hu] at e
  have hn : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  have e' : (EHMaximum.inverse a ha 1 1).val 0=2*((a^2:ℝ):ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    simpa [factor,mul_comm,mul_left_comm,mul_assoc,pow_add] using e.symm
  rw [physical_residual_smooth,fibreExample_gauge,fibreExample_curl,map_zero,map_zero,e']
  simp only [ComplexChart.realOutput,Matrix.cons_val_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  norm_num; ring

/-- The trace row at the bolt sees both the inverse metric and the pullback
weight. This exhibits their two different powers of the cap radius. -/
theorem fibreExample_rows {a : ℝ} (ha : 0<a) :
    physicalResidual a ha (ChartCompactness.coordinates fibreExample) 0 0=8*a^2 ∧
    residual (pull a (ChartCompactness.coordinates fibreExample)) 0 0=8*a^4 := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (ChartCompactness.coordinates fibreExample) :=
    (smooth (fibreExample 0)).prodMk (smooth (fibreExample 1))
  refine ⟨example_physical ha,?_⟩
  rw [residual_scale ha 0 (hs.differentiable (by simp) _),example_physical ha]
  ring

end Ricci5.Kummer.Schauder.Bolt
