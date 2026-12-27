import Ricci5.ShiftedSliceCodazzi

/-! The Ricci contraction of Codazzi. Differentiate the trace by
metric compatibility before imposing any mean-curvature constraint. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

section Metric
variable {m F : CoordinateSpace d → CoordinateMatrix d}

def gradM (u : CoordinateSpace d → CoordinateMatrix d) (p : CoordinateSpace d) (i : Fin d) :
    CoordinateMatrix d := fun j k => D (fun y => u y j k) i p

def C (m : CoordinateSpace d → CoordinateMatrix d) (p : CoordinateSpace d) (i : Fin d) :
    CoordinateMatrix d := fun j k => Γ m p j i k

theorem metric_grad (h : RegularAt m p) (i : Fin d) :
    gradM m p i=(C m p i)ᵀ * m p + m p * C m p i := by
  ext j k
  rw [gradM,metric_derivative h,Matrix.add_apply,add_comm]
  congr 1
  · rw [← lower_gamma h.at_point k i j,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Matrix.transpose_apply,C,real_metric_symm h.at_point k l,mul_comm]
  · exact (lower_gamma h.at_point j i k).symm

theorem grad_mul {A B : CoordinateSpace d → CoordinateMatrix d}
    (a : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) p)
    (b : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) p) (i : Fin d) :
    gradM (fun y => A y * B y) p i=gradM A p i * B p + A p * gradM B p i := by
  ext j k
  simp only [gradM,Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  rw [partial_sum_at (f:=fun l y => A y j l * B y l k) (fun l => (a j l).mul (b l k))]
  exact Finset.sum_congr rfl fun l _ => partial_mul_at (a j l) (b l k) i

theorem trace_covariant (h : RegularAt m p)
    (a : ∀ j k, DifferentiableAt ℝ (fun y => F y j k) p) (i : Fin d) :
    trace ((m p)⁻¹ * (gradM F p i - (C m p i)ᵀ * F p - F p * C m p i)) =
       D (fun y => trace ((m y)⁻¹ * F y)) i p := by
  let T := fun y => (m y)⁻¹ * F y
  have t (j k) : DifferentiableAt ℝ (fun y => T y j k) p := by
    simp only [T,Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun l _ =>
      (FirstJetLimit.inv_entry h.constantJets.entries h.at_point.det_pos.ne' j l).limit_diff.mul
        (a l k)
  have lower (y : CoordinateSpace d) (b : (m y).PosDef) : F y=m y*T y := by
    rw [show m y * T y=m y*((m y)⁻¹ * F y) from rfl,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr b.det_pos.ne'),one_mul]
  have e : gradM F p i=gradM (fun y => m y*T y) p i := by
    ext j k
    apply partial_germ_eq
    filter_upwards [h.positive] with y b
    exact congrArg (fun M => M j k) (lower y b)
  rw [grad_mul (A:=m) (B:=T) (fun j k => (h.smooth j k).differentiableAt (by norm_num)) t,
    metric_grad h] at e
  have r : gradM F p i - (C m p i)ᵀ * F p - F p * C m p i =
      m p*(gradM T p i + C m p i*T p - T p*C m p i) := by
    rw [e,lower p h.at_point]
    noncomm_ring
  rw [r,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr h.at_point.det_pos.ne'),one_mul,trace_sub,trace_add,
    trace_mul_comm (C m p i),add_sub_cancel_right]
  change trace (gradM T p i)=D (fun y => trace (T y)) i p
  simp only [trace,diag_apply]
  rw [partial_sum_at (f:=fun l y => T y l l) (fun l => t l l)]
  rfl
end Metric

def sliceK (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (z : ℝ) (q : CoordinateSpace d) : CoordinateMatrix d :=
  fun j k => secondForm g (insertSlice z q) j k

def meanK (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (z : ℝ) (q : CoordinateSpace d) :=
  trace ((induced g z q)⁻¹ * sliceK g z q)

def divK (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (z : ℝ) (q : CoordinateSpace d) (j : Fin d) :=
  ∑ i, ∑ k, (induced g z q)⁻¹ i k * covK g z q i j k

theorem meanK_d (h : RegularAt g (insertSlice z p)) (j : Fin d) :
    ∑ i, ∑ k, (induced g z p)⁻¹ i k * covK g z p j i k=D (meanK g z) j p := by
  have a (u v : Fin d) : DifferentiableAt ℝ (fun y => sliceK g z y u v) p := by
    have e : DifferentiableAt ℝ (fun y => secondForm g y u v) (insertSlice z p) := by
      simp_rw [K_symbol]
      exact ((depth_diff h).mul (gamma_diff h _ _ _)).neg
    exact e.comp p ((insertSlice_smooth z).differentiable (by norm_num) p)
  unfold meanK
  rw [← trace_covariant (F:=sliceK g z) h.induced a]
  rw [Finset.sum_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,Matrix.sub_apply,gradM,C,
    Matrix.transpose_apply,sliceK,covK]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [real_metric_symm h.induced.at_point.inv k i]
    simp only [mul_comm]

theorem mixed_divergence (h : RegularAt g (insertSlice z p)) (j : Fin d) :
    normalRow g (insertSlice z p) j.succ =
      depth g (insertSlice z p)*(divK g z p j - D (meanK g z) j p) := by
  rw [mixed_ricci h,← meanK_d h]
  simp only [mul_sub,Finset.sum_sub_distrib,divK,induced]

end Ricci5.LocalMetric.ShiftedSlice
