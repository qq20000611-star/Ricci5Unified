import Ricci5.KummerRoughFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Constant linear coordinates on the four-dimensional fibre.
These component identities apply to arbitrary invertible changes of
basis, including the basis chosen from a limiting positive matrix. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}

def one (C : Square) (v : E) (i : I) : ℝ := ∑ a, C a i * v a

def two (C : Square) (A : I → I → ℝ) (i j : I) : ℝ :=
  ∑ a, ∑ b, C a i * C b j * A a b

def three (C : Square) (A : I → I → I → ℝ) (i j k : I) : ℝ :=
  ∑ a, ∑ b, ∑ d, C a i * C b j * C d k * A a b d

def metric (C : Square) (g : MetricField) (x : E) : Square :=
  Cᵀ * g (act C x) * C

def form (C : Square) (v : E → E) (x : E) : E :=
  act Cᵀ (v (act C x))

theorem form_at (C : Square) (v : E → E) (x : E) (i : I) :
    form C v x i = one C (v (act C x)) i := rfl

theorem matrix_at (C : Square) (M : Square) (i j : I) :
    (Cᵀ*M*C) i j = two C M i j := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,two]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem metric_at (C : Square) (g : MetricField) (x : E) (i j : I) :
    metric C g x i j = two C (g (act C x)) i j := matrix_at _ _ _ _

theorem chain {f : E → ℝ} (hf : DifferentiableAt ℝ f (act C x)) (i : I) :
    D (fun y => f (act C y)) i x = ∑ a, C a i * D f a (act C x) := by
  have e : act C (Pi.single i 1) = ∑ a, C a i • (Pi.single a 1 : E) := by
    funext k
    simp [act_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  unfold partialDeriv
  change fderiv ℝ (f ∘ act C) x _ = _
  rw [(hf.hasFDerivAt.comp x (act C).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,e,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem sum_chain {w : I → E → ℝ} (hw : ∀ j, DifferentiableAt ℝ (w j) (act C x))
    (c : I → ℝ) (i : I) :
    D (fun y => ∑ j, c j*w j (act C y)) i x =
    ∑ j, ∑ a, c j*C a i*D (w j) a (act C x) := by
  rw [partial_sum_at (f:=fun j y => c j*w j (act C y))
    (fun j => ((hw j).comp x (act C).differentiableAt).const_mul (c j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partial_scale,chain (hw j),Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm

theorem d_form (hv : ∀ j, DifferentiableAt ℝ (entries v j) (act C x)) (i j : I) :
    D (fun y => form C v y j) i x =
      two C (fun a b => D (entries v b) a (act C x)) i j := by
  simp only [form_at,one,two]
  refine (sum_chain hv (fun a => C a j) i).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Kummer.Schauder.SecondOrder.Frame
