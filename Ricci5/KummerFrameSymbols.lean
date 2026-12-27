import Ricci5.KummerFrameRough

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Entries of the inverse metric, connection and differentiated
connection after changing frame. All derivatives on the right are taken
before the change of coordinates. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}

theorem inverse_entry (C : Square) (g : MetricField) (x : E) (i j : I) :
    (metric C g x)⁻¹ i j = two (C⁻¹)ᵀ ((g (act C x))⁻¹ : Square) i j := by
  rw [←matrix_at,Matrix.transpose_transpose,metric,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.transpose_nonsing_inv,Matrix.mul_assoc]

theorem symbols (hC : IsUnit C.det) (hg : RegularAt g (act C x)) (l i j : I) :
    Γ (metric C g) x l i j =
      ∑ a, C⁻¹ l a * two C (Γ g (act C x) a) i j := by
  have eq : C *ᵥ (fun k => Γ (metric C g) x k i j) =
      fun a => two C (Γ g (act C x) a) i j := funext fun a => gamma hC hg a i j
  change _ = (C⁻¹ *ᵥ (fun a => two C (Γ g (act C x) a) i j)) l
  rw [←eq,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hC,Matrix.one_mulVec]

theorem metric_diff {T : MetricField} (hT : ∀ a b,
    DifferentiableAt ℝ (fun z => T z a b) (act C x)) (i j : I) :
    DifferentiableAt ℝ (fun y => metric C T y i j) x := by
  simp only [metric_at,two]
  exact DifferentiableAt.fun_sum (u:=Finset.univ) fun a _ =>
    DifferentiableAt.fun_sum (u:=Finset.univ) fun b _ =>
      ((hT a b).comp x (act C).differentiableAt).const_mul _

def connection (g : MetricField) (a : I) (z : E) : Square := fun i j => Γ g z a i j

theorem symbol_derivative (hC : IsUnit C.det) (hg : RegularAt g (act C x))
    (l i j k : I) :
    D (fun z => Γ (metric C g) z l i j) k x = ∑ a, C⁻¹ l a *
      three C (fun u b d => D (fun z => Γ g z a b d) u (act C x)) k i j := by
  let F (a : I) (y : E) := C⁻¹ l a * metric C (connection g a) y i j
  have hm (a b d : I) : DifferentiableAt ℝ (fun z => connection g a z b d) (act C x) :=
    gamma_diff hg a b d
  have h (a : I) : DifferentiableAt ℝ (F a) x :=
    (metric_diff (T:=connection g a) (hm a) i j).const_mul _
  have he : (fun z => Γ (metric C g) z l i j) =ᶠ[𝓝 x] fun z => ∑ a, F a z := by
    filter_upwards [(act C).continuous.continuousAt.eventually hg.near] with z hz
    simpa only [F,metric_at,connection] using! symbols hC hz l i j
  rw [partial_germ_eq he,partial_sum_at (f:=F) h]
  apply Finset.sum_congr rfl
  intro a _
  unfold F
  rw [partial_scale,d_metric (g:=connection g a) (hm a)]
  rfl

end Ricci5.Kummer.Schauder.SecondOrder.Frame
