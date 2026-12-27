import Ricci5.KummerB4SpatialRates
import Ricci5.KummerB4DerivFrame
import Ricci5.KummerB4Slots

/-! # Applying a differentiable field of frames on a fixed spatial chart -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


structure BasisD (u : Chart V → LinearJet V) (p : Chart V) : Prop where
  first : ∀ x y, HasDerivAt (fun l => (u (step p x l)).A y) ((u p).B x y) 0
  second : ∀ x y z, HasDerivAt (fun l => (u (step p x l)).B y z) ((u p).C x y z) 0

omit [FiniteDimensional ℝ V] in
theorem product_rule {g : ℝ → Form V} {x y : ℝ → V} {dg : Form V} {dx dy : V}
    (m : HasDerivAt g dg 0) (u : HasDerivAt x dx 0) (v : HasDerivAt y dy 0) :
    HasDerivAt (fun l => g l (x l) (y l))
      (dg (x 0) (y 0) + g 0 dx (y 0) + g 0 (x 0) dy) 0 := by
  simpa only [add_apply] using! (m.clm_apply u).clm_apply v

variable {g : Chart V → Jet V} {u : Chart V → LinearJet V} {p : Chart V}
namespace BasisD
variable (r : BasisD u p) (e : Differentiates g p)
include r e

theorem first_act (x y z : V) :
    HasDerivAt (fun l => ((u (step p x l)).act (g (step p x l))).val y z)
      (((u p).act (g p)).d x y z) 0 := by
  simp only [LinearJet.act_val,LinearJet.act_d]
  simpa only [step_zero] using! product_rule (e.first x) (r.first x y) (r.first x z)

theorem second_act (t x y z : V) :
    HasDerivAt (fun l => ((u (step p t l)).act (g (step p t l))).d x y z)
      (((u p).act (g p)).dd t x y z) 0 := by
  have a := product_rule (evald (e.second t) x) (r.first t y) (r.first t z)
  have b := product_rule (e.first t) (r.second t x y) (r.first t z)
  have c := product_rule (e.first t) (r.first t y) (r.second t x z)
  simp only [LinearJet.act_d,LinearJet.act_dd]
  simpa only [step_zero,Pi.add_apply,add_assoc] using! ((a.add b).add c)

theorem act (a : Frame V ι) :
    Differentiates (fun z => (u z).act (g z)) p where
  first t := derive a fun x => derive a fun y => r.first_act e t x y
  second t := derive a fun x => derive a fun y => derive a fun z => r.second_act e t x y z
end BasisD
end Weak

end Ricci5.Kummer.Residual
