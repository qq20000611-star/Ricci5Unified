import Ricci5.KummerB3Slots

/-! # Leibniz rule for the reference connection and its change -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}

variable {C : Connection}
def dotC (C : Connection) (x : Space5) (a : D) : Conn D :=
  fun i j k => ∂ₓ (fun y => C y i j k) a x

theorem slots_rate (h : ∀ i j k, DifferentiableAt ℝ (fun y => C y i j k) x)
    (t : EntryDiff g x) (a : D) :
    diff₁ (fun y => slots (C y) (g y)) x a =
      slots (dotC C x a) (g x) + slots (C x) (matD g a x) := by
  funext i
  ext j k
  have s (l) := ((h i j l).fun_mul (t l k)).fun_add ((h i k l).fun_mul (t j l))
  simp only [diff₁,slots,of_apply,Pi.add_apply,Matrix.add_apply]
  rw [partial_sum_at (f := fun l y => C y i j l * g y l k + C y i k l * g y j l) s,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have u := (h i j l).fun_mul (t l k)
  have v := (h i k l).fun_mul (t j l)
  simp only [partialDeriv,fderiv_fun_add u v,dotC,matD,_root_.add_apply]
  change ∂ₓ (fun y => C y i j l * g y l k) a x + ∂ₓ (fun y => C y i k l * g y j l) a x = _
  rw [partial_mul_at (h _ _ _) (t _ _),partial_mul_at (h _ _ _) (t _ _)]
  unfold partialDeriv
  ring

theorem excess_diff (h : RegularAt f x) (r : Smooth C x) (i j k) :
    DifferentiableAt ℝ (fun y => excess C f y i j k) x :=
  ((gamma_diff h k i j).sub (r.diff i j k)).congr_of_eventuallyEq (excess_eq h r i j k)

theorem slots_covariant (h : RegularAt f x) (r : Smooth C x) (t : EntryDiff g x) (a : D) :
    diff₁ (fun y => slots (excess C f y) (g y)) x a =
      slots (change C f x a) (g x) + slots (excess C f x) (grad C g x a) +
      twist (conn (C x) a) (slots (excess C f x) (g x)) := by
  have p : matD g a x = grad C g x a + twoSlots (conn (C x) a) (g x) := by
    ext i j
    simp [grad_apply,twoSlots,conn,matD]
  have v : dotC (excess C f) x a =
      change C f x a + rotated (conn (C x) a) (excess C f x) :=
    funext fun i => funext fun j => funext fun k => gamma_rate h r _ _ _ _
  rw [slots_rate (excess_diff h r) t,v,p,(slots_add _ _ _ 0).1,(slots_add _ 0 _ _).2,← slots_twist]
  abel

end Ricci5.Kummer.Projection.Tensor.Coordinate
