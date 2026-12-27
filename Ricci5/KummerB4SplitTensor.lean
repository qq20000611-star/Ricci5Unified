import Ricci5.KummerB4ResidualTensor
import Ricci5.KummerB4Reassemble
import Ricci5.KummerB4Physical

/-! # A tensor constructed only from the combined jets of parabolic weight at most two -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
open MeasureTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Type*} [Fintype ι]

namespace Coefficient
variable (B : Coefficient X P) (u : Low P) (r : Raw (Space X))
  (a : Frame (Space X) ι)

def splitForm : Form (Space X) :=
  let w := B.shift u 0
  Shift.evolutionForm r.g r.dt (B.mixed u) (B.c u) (B.dc u 0) +
    r.k • modifiedForm a (w.split r.back) r.refInv (w.split r.g) r.b -
    lieForm r.g r.u (w.insert r.u r.du)

def coordinateForm : Form (Space X) :=
  slot2 x y => B.splitForm u r a (shear (B.s u) x) (shear (B.s u) y)

theorem splitForm_apply (x y : Space X) :
    B.splitForm u r a x y = B.splitValue u r a x y := rfl

theorem coordinateForm_apply (x y : Space X) :
    B.coordinateForm u r a x y = B.coord u r a x y := rfl

theorem read_split (x y : Space X) :
    B.coordinateForm u r a ((B.shift u 0).J x) ((B.shift u 0).J y) =
    B.splitForm u r a x y := B.agrees u r a x y

theorem raw_eq {v : High P} (s : ∀ x y, B.dd x y = B.dd y x)
    (m : r.back.Metric r.refInv) (n : r.g.Metric r.b) :
    (B.raw u v r).tensor a = B.coordinateForm u r a := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  exact (B.matches_classical u v r a s m n x y).symm
end Coefficient

end Weak

end Ricci5.Kummer.Residual
