import Ricci5.KummerFrameTensor

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The inhomogeneous term in the transformation of the Christoffel
symbols vanishes for constant linear coordinates. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}

theorem inverse (h : IsUnit C.det) (M : Square) : C*(Cᵀ*M*C)⁻¹*Cᵀ=M⁻¹ := by
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,←mul_assoc,
    Matrix.mul_nonsing_inv _ h,one_mul,mul_assoc,Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose C h),
    mul_one]

theorem first_kind (hg : RegularAt g (act C x)) (p i j : I) :
    firstKind (metric C g) x p i j = three C (firstKind g (act C x)) p i j := by
  have h := fun a b => (hg.smooth a b).differentiableAt (by norm_num)
  let T : Triple := fun a b d => D (fun z => g z b d) a (act C x)
  have e (k l n : I) : D (fun y => metric C g y l n) k x = three C T k l n :=
    d_metric h k l n
  rw [firstKind,e,e,e,swap₁₂ C T i j p,rotate₃ C T p i j,rotate₃ C _ p i j]
  simp only [three,firstKind,T,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem first_vector (hg : RegularAt g (act C x)) (i j : I) :
    (fun p => firstKind (metric C g) x p i j) =
    Cᵀ *ᵥ (fun a => two C (firstKind g (act C x) a) i j) := by
  funext p
  rw [first_kind hg]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,two,three,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem gamma (hC : IsUnit C.det) (hg : RegularAt g (act C x)) (a i j : I) :
    ∑ l, C a l * Γ (metric C g) x l i j = two C (Γ g (act C x) a) i j := by
  change (C *ᵥ (fun l => Γ (metric C g) x l i j)) a = _
  rw [gamma_vec,first_vector hg,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,metric,
    inverse hC]
  have e (k b : I) : Γ g (act C x) a k b =
      ((g (act C x))⁻¹ *ᵥ (fun p => firstKind g (act C x) p k b)) a :=
    congrFun (gamma_vec g (act C x) k b) a
  simp only [two,e,Matrix.mulVec,dotProduct,Finset.mul_sum]
  conv_rhs => rw [rotate]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Kummer.Schauder.SecondOrder.Frame
