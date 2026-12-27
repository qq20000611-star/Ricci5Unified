import Ricci5.KummerB3Phase

/-! # Three separate integral identities for the constrained core -/
noncomputable section
open Matrix MeasureTheory
namespace Ricci5.Kummer.Projection.Tensor.Phase
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → Point} {Z : X → Test}

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] in
private theorem cancel_one {f g w : X → ℝ}
    (h : Integrable f μ) (a : Integrable w μ ∧ (∫ x, w x ∂μ) = 0)
    (e : ∀ x, w x = f x + g x) :
    Integrable g μ ∧ (∫ x, f x ∂μ) = -(∫ x, g x ∂μ) := by
  have b : w = fun x => f x+g x := funext e
  have c : g = fun x => w x - f x := funext fun x => by rw [e]; ring
  have d : Integrable g μ := c.symm ▸ a.1.sub' h
  refine ⟨d,eq_neg_of_add_eq_zero_left ?_⟩
  rw [← integral_add h d,← b]
  exact a.2

variable (m : Phase μ u Z)
include m

theorem projected_t (h : Integrable (fun x => (Z x).eval (u x).m (u x).w.dt) μ) :
    Integrable (fun x => contract (vertical (u x).w.h) ((Z x).Jt (u x).m)) μ ∧
    (∫ x, (Z x).eval (u x).m (u x).w.dt ∂μ) =
      -(∫ x, contract (vertical (u x).w.h) ((Z x).Jt (u x).m) ∂μ) := by
  apply cancel_one h (m.time.first_zero)
  intro x
  have a := m.jets x
  simp only [Curve.φ',m.time.ratio,one_mul,Curve.J,Curve.J',Test.eval,Test.J,
    Test.Jt,a.tb,a.tS,a.tZ,a.tV,a.th,a.tk]

theorem projected_z
    (h : Integrable (fun x => (Z x).eval (u x).m (vertical ((u x).w.d 0))) μ) :
    Integrable (fun x => contract (vertical (u x).w.h) ((Z x).Jz (u x).m)) μ ∧
    (∫ x, (Z x).eval (u x).m (vertical ((u x).w.d 0)) ∂μ) =
      -(∫ x, contract (vertical (u x).w.h) ((Z x).Jz (u x).m) ∂μ) := by
  apply cancel_one h (m.axial.first_zero m.axial.origin)
  intro x
  have a := m.jets x
  simp only [Curve.φ',m.axial.ratio,one_mul,Curve.J,Curve.J',Test.eval,Test.J,
    Test.Jz,a.zb,a.zS,a.zZ,a.zV,a.zh,a.zk]

/-- Only w and D_z w occur on the right. -/
theorem projected_zz
    (h : Integrable (fun x => (Z x).eval (u x).m (vertical (u x).w.zz)) μ) :
    let r := fun x => 2 * contract (vertical ((u x).w.d 0)) ((Z x).Jz (u x).m) +
      contract (vertical (u x).w.h) ((Z x).Jzz (u x).m)
    Integrable r μ ∧
    (∫ x, (Z x).eval (u x).m (vertical (u x).w.zz) ∂μ) = -(∫ x, r x ∂μ) := by
  apply cancel_one h m.axial.second_zero
  intro x
  have a := m.jets x
  simp only [Curve.φ'',m.axial.ratio,one_mul,Curve.J,Curve.J',Curve.J'',Test.eval,Test.J,
    Test.Jz,Test.Jzz,a.zb,a.zS,a.zR,a.zZ,a.zV,a.zW,a.zh,a.zk,a.zl,add_assoc]

end Ricci5.Kummer.Projection.Tensor.Phase
