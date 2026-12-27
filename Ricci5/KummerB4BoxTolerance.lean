import Ricci5.KummerB4Tolerance

/-! # One smallness threshold for both the resolved and the regular metric -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {d : Grid I} {p : I → Scale}
namespace Box
variable {o : Box I X} {c A : ℝ} {C : I → ℝ}

structure Values (o : Box I X) (p : I → Scale) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  lift : ∀ i, ‖(o.v i).1.val‖ ≤ A * (p i.1).reg
  field : ∀ i, ‖(o.w i).1.val‖ ≤ A * (p i.1).omega
  cutoff : ∀ i, |o.χ i| ≤ 1

theorem Values.size (a : o.Values p A)
    (u : ∀ i, (p i).ε ≤ tolerance c A) (v : ∀ i, (p i).gain ≤ tolerance c A)
    (i : Points I) :
    ‖(o.v i).1.val‖ ≤ c/2 ∧ ‖(o.v i + o.cut i).1.val‖ ≤ c/2 := by
  have t := (p i.1).reg_le_gauge.trans
    (mul_le_of_le_one_right (p i.1).nn (p i.1).unit)
  refine tolerance_sum (p i.1).nn (p i.1).gain_pos.le (u i.1) (v i.1)
    ((a.lift i).trans (mul_le_mul_of_nonneg_left t a.nonneg)) (y:=(o.cut i).1.val) ?_
  change ‖o.χ i • (o.w i).1.val‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (a.cutoff i)).trans ((a.field i).trans
    (mul_le_mul_of_nonneg_left (p i.1).size a.nonneg))

theorem Data.uniform (h : o.Data d p C) (q : o.Symmetric) (t : 0 < c)
    (g : ∀ i, Elliptic c (o.z.actual i).metric.val)
    (g₀ : ∀ i, Elliptic c (o.z.regular i).metric.val)
    (a : o.Values p A) (u : ∀ i, (p i).ε ≤ tolerance c A)
    (v : ∀ i, (p i).gain ≤ tolerance c A) :
    o.refresh.Sound d ∧ Base.Accept o.z.regular o.v o.refresh.rF d :=
  h.sound_of_norm q t g g₀ (fun i => (a.size u v i).1) (fun i => (a.size u v i).2)

end Box

end Ricci5.Kummer.Residual
