import Ricci5.KummerB4Slots

/-! # The chain rule for changing the independent variables and the frame together -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Change
variable (c : Change V)

structure Relates (l r : LinearJet V) : Prop where
  A : ∀ y, r.A y = l.A (c.J y)
  B : ∀ x y, r.B x y = l.B (c.J x) (c.J y) + l.A (c.K x y)
  C : ∀ t x y, r.C t x y = l.C (c.J t) (c.J x) (c.J y) +
    l.B (c.K t x) (c.J y) + l.B (c.J x) (c.K t y) +
    l.B (c.J t) (c.K x y) + l.A (c.T t x y)

variable {c} {l r : LinearJet V}

theorem Relates.pulls (p : c.Relates l r) (g : Jet V) :
    c.Pulls (l.act g) (r.act (g.along c.J.toContinuousLinearMap c.K)) := by
  constructor
  · intro x y
    simp only [LinearJet.act_val,p.A,Jet.along_val]
  · intro x y z
    simp only [LinearJet.act_val,LinearJet.act_d,p.A,p.B,Jet.along_val,Jet.along_d,
      ContinuousLinearEquiv.coe_coe,map_add,add_apply]
    ring
  intro t x y z
  simp only [LinearJet.act_val,LinearJet.act_d,LinearJet.act_dd,p.A,p.B,p.C,
    Jet.along_val,Jet.along_d,Jet.along_dd,ContinuousLinearEquiv.coe_coe,map_add,add_apply]
  ring

end Change

omit [FiniteDimensional ℝ V] in
theorem jet_ext {g h : Jet V}
    (a : ∀ x y, g.val x y = h.val x y)
    (b : ∀ x y z, g.d x y z = h.d x y z)
    (e : ∀ t x y z, g.dd t x y z = h.dd t x y z) : g = h := by
  exact Prod.ext (by ext x y; exact a _ _) (Prod.ext (by ext x y z; exact b _ _ _)
    (by ext t x y z; exact e _ _ _ _))

omit [FiniteDimensional ℝ V] in
theorem Jet.add_val (g h : Jet V) : (g+h).val = g.val + h.val := rfl
omit [FiniteDimensional ℝ V] in
theorem Jet.add_d (g h : Jet V) : (g+h).d = g.d + h.d := rfl
omit [FiniteDimensional ℝ V] in
theorem Jet.add_dd (g h : Jet V) : (g+h).dd = g.dd + h.dd := rfl

theorem LinearJet.add (l : LinearJet V) (g h : Jet V) :
    l.act (g+h) = l.act g + l.act h := by
  apply jet_ext <;> intros <;>
    simp only [act_val,act_d,act_dd,Jet.add_val,Jet.add_d,Jet.add_dd,add_apply]
  all_goals ring

theorem Jet.along_add (g h : Jet V) (J : Lin V V) (K : Bi V V) :
    (g+h).along J K = g.along J K + h.along J K := by
  apply jet_ext <;> intros <;>
    simp only [along_val,along_d,along_dd,add_val,add_d,add_dd,add_apply]
  ring

end Ricci5.Kummer.Residual
