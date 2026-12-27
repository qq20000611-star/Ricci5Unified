import Ricci5.KummerFrameChristoffel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Covariant derivatives in an arbitrary constant linear fibre frame. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}

theorem gamma_pair (hC : IsUnit C.det) (hg : RegularAt g (act C x)) (w : E) (i j : I) :
    ∑ l, Γ (metric C g) x l i j * one C w l =
      two C (fun a b => ∑ l, Γ g (act C x) l a b * w l) i j := by
  calc
    _ = ∑ a, (∑ l, C a l * Γ (metric C g) x l i j) * w a := by
      simp only [one,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [gamma hC hg,two,Finset.sum_mul,Finset.mul_sum]
      conv_rhs => rw [rotate]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

theorem first (hC : IsUnit C.det) (hg : RegularAt g (act C x))
    (hv : ∀ j, DifferentiableAt ℝ (entries v j) (act C x)) :
    gradOne (metric C g) (form C v) x = metric C (gradOne g v) x := by
  ext i j
  rw [metric_at,gradOne,connOne,d_form hv]
  simp only [form_at,gamma_pair hC hg,two,gradOne,connOne,mul_sub,Finset.sum_sub_distrib]
  rfl

theorem pair_tensor (hC : IsUnit C.det) (hg : RegularAt g (act C x))
    (A : I → I → ℝ) (i j k : I) :
    ∑ l, Γ (metric C g) x l i j * two C A l k =
      three C (fun a b d => ∑ l, Γ g (act C x) l a b * A l d) i j k := by
  let w : E := fun l => one C (A l) k
  have fw (l : I) : two C A l k = one C w l := by
    simp only [two,one,w,Finset.mul_sum,mul_assoc]
  simp only [fw]
  rw [gamma_pair hC hg]
  simp only [two,w,one,three,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem last_pair (hC : IsUnit C.det) (hg : RegularAt g (act C x))
    (A : I → I → ℝ) (i j k : I) :
    ∑ l, Γ (metric C g) x l i k * two C A j l =
      three C (fun a b d => ∑ l, Γ g (act C x) l a d * A b l) i j k := by
  have fw (l : I) : two C A j l = two C (fun a b => A b a) l j := by
    unfold two
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [fw]
  rw [pair_tensor hC hg]
  unfold three
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Kummer.Schauder.SecondOrder.Frame
