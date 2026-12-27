import Ricci5.SliceGauss
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Axial Ricci curvature at a pole of an exceptional curve for a zero-shift
metric. The fibre matrix away from the pole is arbitrary. The computation
uses the coordinate Riemann tensor of the five-dimensional flow interface. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.Axial
open LocalMetric

abbrev FibreMatrix := Matrix (Fin 4) (Fin 4) ℝ

/-- The lifted circle through the origin of an exceptional chart. -/
def axis (z : ℝ) : Space5 := z • (Pi.single 0 (1 : ℝ) : Space5)

@[simp] theorem axis_zero (z : ℝ) : axis z 0 = z := by simp [axis]
@[simp] theorem axis_succ (z : ℝ) (i : Fin 4) : axis z i.succ = 0 := by simp [axis]

private theorem partial_axis {f : Space5 → ℝ} {z : ℝ} (hf : DifferentiableAt ℝ f (axis z)) :
    partialDeriv f 0 (axis z) = deriv (fun u => f (axis u)) z := by
  have h : HasDerivAt axis (Pi.single 0 (1 : ℝ)) z := by
    simpa [axis] using! (hasDerivAt_id z).smul_const (Pi.single 0 (1 : ℝ) : Space5)
  exact (hf.hasFDerivAt.comp_hasDerivAt z h).deriv.symm

/-- The axial entry may vary along the circle. It is independent of the
four fibre coordinates. -/
def block (c : ℝ → ℝ) (H : Space5 → FibreMatrix) (x : Space5) : MetricMatrix :=
  fun i j => Fin.cases (Fin.cases (c (x 0)) (fun _ => 0) j)
    (fun u => Fin.cases 0 (H x u) j) i

private theorem row (c : ℝ → ℝ) (H : Space5 → FibreMatrix) (x : Space5) (i : Index5) :
    block c H x 0 i = if i = 0 then c (x 0) else 0 := by
  cases i using Fin.cases <;> simp [block]

private theorem col (c : ℝ → ℝ) (H : Space5 → FibreMatrix) (x : Space5) (i : Index5) :
    block c H x i 0 = if i = 0 then c (x 0) else 0 := by
  cases i using Fin.cases <;> simp [block]

private theorem partial_base {c : ℝ → ℝ} (hc : Differentiable ℝ c) (x : Space5) (i : Index5) :
    partialDeriv (fun y : Space5 => c (y 0)) i x = if i=0 then deriv c (x 0) else 0 := by
  have he := (hc (x 0)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) 0 x)
  change fderiv ℝ (c ∘ fun y : Space5 => y 0) x _ = _
  rw [he.fderiv]
  by_cases hi : i=0 <;> simp [hi,Ne.symm]

private theorem base_partial_symm {c : ℝ → ℝ} (hc : Differentiable ℝ c)
    (H : Space5 → FibreMatrix) (x : Space5) (i j : Index5) :
    partialDeriv (fun y => block c H y 0 j) i x =
      partialDeriv (fun y => block c H y i 0) j x := by
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [row,col,hi,hj,partial_base hc]

private theorem mixed (c : ℝ → ℝ) (hc : Differentiable ℝ c) (H : Space5 → FibreMatrix)
    (x : Space5) (m j : Index5) :
    christoffel (block c H) x m j 0 = (1/2:ℝ) * ∑ l, (block c H x)⁻¹ m l *
      partialDeriv (fun y => block c H y j l) 0 x := by
  unfold christoffel
  simp_rw [base_partial_symm hc H x j]
  simp

private theorem mixed_swap (c : ℝ → ℝ) (hc : Differentiable ℝ c) (H : Space5 → FibreMatrix)
    (x : Space5) (m j : Index5) :
    christoffel (block c H) x m 0 j = christoffel (block c H) x m j 0 := by
  rw [mixed c hc]; unfold christoffel
  simp_rw [base_partial_symm hc H x j, row, col]
  simp

set_option maxRecDepth 2500 in
private theorem gamma_vertical_zero {c : ℝ → ℝ} (hc : Differentiable ℝ c)
    (H : Space5 → FibreMatrix) {x : Space5} (hx : (block c H x).PosDef)
    (i : Fin 4) : christoffel (block c H) x i.succ 0 0 = 0 := by
  have hc0 : c (x 0) ≠ 0 := (metric_diag_pos hx 0).ne'
  have hinv := congrArg (fun M : MetricMatrix => M i.succ 0)
    ((block c H x).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hx.det_pos.ne'))
  simp [Matrix.mul_apply, col, mul_ite] at hinv
  have hi : (block c H x)⁻¹ i.succ 0 = 0 := hinv.resolve_right hc0
  rw [mixed c hc]
  rw [Fin.sum_univ_succ]
  simp [hi,show ∀ (u : Space5) (j : Fin 4), block c H u 0 j.succ=0 from fun _ _ => rfl]

/-- The two tangent lengths squared and two normal lengths squared at the pole. -/
def weights (c b : ℝ) : Index5 → ℝ := ![c,b,b,1/(4*b),1/(4*b)]

private def rates (v w : ℝ) : Index5 → ℝ := ![v,w,w,-w,-w]

private theorem diagonal_inverse {w : Index5 → ℝ} (hw : ∀ i, w i ≠ 0) :
    (diagonal w)⁻¹ = diagonal (fun i => (w i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  by_cases hij : i=j <;> simp [Matrix.one_apply,hij,hw]

variable {c b : ℝ → ℝ} {H : Space5 → FibreMatrix}

private theorem logarithmic_weights (hb : Differentiable ℝ b)
    {z : ℝ} (h₀ : c z ≠ 0) (h₁ : b z ≠ 0) (i : Index5) :
    (1/2:ℝ)*(weights (c z) (b z) i)⁻¹ * deriv (fun u => weights (c u) (b u) i) z =
      rates (deriv c z/(2*c z)) (deriv b z/(2*b z)) i := by
  have hd : deriv (fun r => (b r)⁻¹) z = -deriv b z/(b z)^2 := ((hb z).hasDerivAt.inv h₁).deriv
  fin_cases i <;> simp [weights,rates,hd] <;> field_simp [h₀,h₁]

private theorem gamma_axis (hc : Differentiable ℝ c) (hb : Differentiable ℝ b)
    (hpos : ∀ z, 0 < b z) (reg : ∀ z, RegularAt (block c H) (axis z))
    (trace : ∀ z, block c H (axis z) = diagonal (weights (c z) (b z)))
    (z : ℝ) (m j : Index5) :
    christoffel (block c H) (axis z) m j 0 =
      diagonal (rates (deriv c z/(2*c z)) (deriv b z/(2*b z))) m j := by
  have h₀ : 0 < c z := by simpa [block] using metric_diag_pos (reg z).at_point 0
  have hn (i : Index5) : weights (c z) (b z) i ≠ 0 := by fin_cases i <;> simp [weights,h₀.ne',(hpos z).ne']
  rw [mixed c hc, trace z, diagonal_inverse hn]
  simp only [Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [partial_axis (((reg z).smooth j m).differentiableAt (by norm_num))]
  simp_rw [trace,Matrix.diagonal_apply]
  by_cases he : j=m
  · subst j
    simpa [mul_assoc] using logarithmic_weights hb h₀.ne' (hpos z).ne' m
  · simp [he,Ne.symm he]

/-- Axial Ricci at the pole depends on the variation of the bolt area
coefficient b. All axial-lapse derivatives cancel, even for a variable lapse. -/
theorem ricci_axis (hc : Differentiable ℝ c) (hb : Differentiable ℝ b)
    (hpos : ∀ z, 0 < b z) (reg : ∀ z, RegularAt (block c H) (axis z))
    (trace : ∀ z, block c H (axis z) = diagonal (weights (c z) (b z))) (z : ℝ) :
    ricci (block c H) (axis z) 0 0 = -(deriv b z / b z)^2 := by
  let g := block c H
  let x := axis z
  let v := deriv c z / (2*c z)
  let w := deriv b z / (2*b z)
  have hgamma := gamma_axis hc hb hpos reg trace
  have hvertical (i : Fin 4) :
      partialDeriv (fun y => christoffel g y i.succ 0 0) i.succ x = 0 := by
    rw [partial_germ_eq ((reg z).positive.mono fun _ hy => gamma_vertical_zero hc H hy i)]
    exact partialDeriv_const 0 _ _
  have hdiff (i : Fin 4) := gamma_diff (reg z) i.succ i.succ 0
  have htrace (u : ℝ) : ∑ i : Fin 4, christoffel g (axis u) i.succ i.succ 0 = 0 := by
    simp only [g,hgamma,diagonal_apply_eq]
    simp [Fin.sum_univ_succ,rates]
  have hsum : (∑ i : Fin 4, partialDeriv (fun y => christoffel g y i.succ i.succ 0) 0 x) = 0 := by
    calc
      _ = partialDeriv (fun y => ∑ i : Fin 4, christoffel g y i.succ i.succ 0) 0 x :=
        (partial_sum_at (f:=fun (i : Fin 4) y => christoffel g y i.succ i.succ 0) hdiff 0).symm
      _ = deriv (fun u => ∑ i : Fin 4, christoffel g (axis u) i.succ i.succ 0) z :=
        partial_axis (z:=z) (DifferentiableAt.fun_sum (fun i _ => hdiff i))
      _ = 0 := by rw [funext htrace]; simp
  have hR (i : Fin 4) : riemann g x i.succ 0 i.succ 0 =
      -partialDeriv (fun y => christoffel g y i.succ i.succ 0) 0 x +
        v * rates v w i.succ - (rates v w i.succ)^2 := by
    rw [riemann,hvertical,zero_sub]
    simp only [g,x,mixed_swap c hc H,hgamma,Matrix.diagonal_apply]
    simp [v,w,rates,Finset.sum_sub_distrib,ite_mul,mul_ite,hgamma,sq]
    ring
  change (∑ i : Index5, riemann g x i 0 i 0) = _
  rw [Fin.sum_univ_succ]
  have hzero : riemann g x 0 0 0 0 = 0 := by simp [riemann]
  simp only [hzero,zero_add,hR,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,hsum,neg_zero]
  simp [Fin.sum_univ_succ,rates,w]
  ring

end Ricci5.Kummer.Axial
