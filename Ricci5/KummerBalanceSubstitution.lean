import Ricci5.KummerBalanceAdjust
import Ricci5.KummerBalanceStripped

/-! # The exact correction when the shear slope is held fixed under differentiation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {g f : Jet V} {b d : Sharp V}
  (a : Frame V ι) (m : g.Metric b) (x y : V)

namespace Stripped
variable {L N : LinearJet V} {C : Bi V V} {D : Tri V V}

structure Related (L N : LinearJet V) (C : Bi V V) (D : Tri V V) : Prop where
  sym : ∀ x y, C x y = C y x
  derivative : ∀ t x y, D t x y = D t y x
  value : N.A = L.A
  first : ∀ x y, N.B x y = L.B x y + L.A (C x y)
  next : ∀ t x y, N.C t x y = L.C t x y + L.B t (C x y) + L.A (D t x y)

theorem Related.adjust (r : Related L N C D) (g : Jet V) :
    Adjust (L.act g) (gradient g N) (second g L N) C D := by
  refine ⟨r.sym,r.derivative,?_,?_⟩
  · ext x y z
    simp only [gradient,add_apply,LinearJet.act_d,metricChange,bundle3_apply,
      LinearJet.act_val,r.value,r.first,map_add]
    ring
  intro t
  ext x y z
  simp only [second_apply,add_apply,LinearJet.act_dd,metricChange,bundle3_apply,
    LinearJet.act_val,LinearJet.act_d,r.first,r.next,map_add]
  ring

end Stripped

end Ricci5.Balance
