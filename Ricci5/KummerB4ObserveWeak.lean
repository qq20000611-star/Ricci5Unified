import Ricci5.KummerB4Unscaled
import Ricci5.KummerB4Physical

/-! # Reading the combined distribution in the actual shifted frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


namespace Coefficient
variable (B : Coefficient X P) (u : Low P) (r : Raw (Space X))

def background : Base X :=
  (B.shift u 0,r.back,r.refInv,r.k,B.mixed u,B.c u,B.dc u 0,r.u,r.du)

def entry (t : Form (Space X)) (v : ChangeField X) (g : Jet X) (b : Sharp X)
    (w : ChangeField X) : Physical X :=
  ⟨B.background u r,t,v,r.b,g,b,w⟩

theorem physical_value (t : Form (Space X)) (v : ChangeField X) (g : Jet X) (b : Sharp X)
    (w : ChangeField X) (a : Frame X ι)
    (m : r.g = r.back+v.1) (e : r.dt = t+v.2) (x y : Space X) :
    B.coord u r a.axial ((B.shift u 0).J x) ((B.shift u 0).J y) =
    (B.entry u r t v g b w).combined a x y := by
  rw [agrees,splitValue,m,e]
  rfl
end Coefficient
end Weak

end Ricci5.Kummer.Residual
