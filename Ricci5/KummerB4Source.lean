import Ricci5.KummerB4HigherBounds
import Ricci5.KummerB4QuadraticDiff
import Ricci5.KummerB4InverseBounds

/-! # The regular source is exactly quadratic in the lapse defect and the regular jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

abbrev RegArg (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ℝ × Jet V
variable (a : Frame V ι) (x y : V)
def sourcePart (D : Coeff V) (z : RegArg V) :=
  -z.1 * flatLap a D.2.1 z.2 x y + higher a x y D z.2

def regularData (f : Form V) (b : Sharp V) (h : Jet V) (k : ℝ) (r : Sharp V) :
    Coeff V := (Jet.const f,b,f+h.val,r,k)

theorem source_identity (f : Form V) (b : Sharp V) (h : Jet V) (k : ℝ) (r : Sharp V) :
    sourcePart a x y (regularData f b h k r) (k-1,h) = regularQ a f b h k r x y := by
  simp only [sourcePart,regularData,higher,spatialError,flat_hess,flat_grad,regularQ]

theorem source_degree : Homogeneous 2 (sourcePart a x y) where
  smooth := by unfold sourcePart higher; fun_prop
  scale D z s := by
    simp only [sourcePart,Prod.smul_fst,Prod.smul_snd,(higher_degree a x y).scale,flatLap,
      Jet.smul_dd,smul_apply,smul_eq_mul,←Finset.mul_sum]
    ring

end Ricci5.Kummer.Residual
