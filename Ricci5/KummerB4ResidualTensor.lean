import Ricci5.KummerB4RicciForm
import Ricci5.KummerB4Coordinate

/-! # A continuous bilinear form for the full residual on coordinate jets -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]


def vectorDifferential (a : Frame V ι) (f : Jet V) (d : Sharp V)
    (g : Jet V) (b : Sharp V) : Lin V V :=
  bundle (vectorD a f d g b)
    (by
      intro x y
      simp only [vectorD,Frame.trace,sub_apply,map_add,add_apply,derivInv_apply,map_neg,
        Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib]
      module)
    (by
      intro r x
      simp only [vectorD,Frame.trace,sub_apply,map_smul,smul_apply,derivInv_apply,map_neg,
        Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.smul_sum]
      module)

def modifiedForm (a : Frame V ι) (f : Jet V) (d : Sharp V)
    (g : Jet V) (b : Sharp V) : Form V :=
  (2:ℝ) • ricciForm a g b -
    lieForm g (vector a f d g b) (vectorDifferential a f d g b)

theorem modifiedForm_apply (a : Frame V ι) (f : Jet V) (d : Sharp V)
    (g : Jet V) (b : Sharp V) (x y : V) :
    modifiedForm a f d g b x y = modified a f d g b x y := rfl

namespace Weak.Raw
variable (r : Raw V) (a : Frame V ι)
def tensor : Form V :=
  r.dt + r.k • modifiedForm a r.back r.refInv r.g r.b - lieForm r.g r.u r.du

theorem tensor_apply (x y : V) : r.tensor a x y = r.expression a x y := rfl

end Weak.Raw

end Ricci5.Kummer.Residual
