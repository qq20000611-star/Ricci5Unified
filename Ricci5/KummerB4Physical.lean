import Ricci5.KummerB4CoIndependence
import Ricci5.KummerB4Coordinate

/-! # Coordinate and split representatives from the same spacetime jets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


namespace Coefficient
variable (B : Coefficient X P) (u : Low P) (v : High P)
variable (r : Raw (Space X))

def raw : Raw (Space X) :=
  let w := B.shift u v
  (w.coord r.back,w.sharp r.refInv,w.coord r.g,w.sharp r.b,w.rate r.g r.dt (B.st u v),
    r.k,up (B.c u)+r.u,up.comp (B.dc u v)+r.du)

variable (a : Frame (Space X) ι)

def values := (B.raw u (0 : High P) r).first a

theorem independent : (B.raw u v r).first a = B.values u r a := by
  simp only [values,Raw.first,Raw.W,vector,raw,Raw.g,Raw.b,Raw.k,Raw.u,Raw.back,Raw.refInv,
    Shift.coord,LinearJet.act,Jet.val,Jet.d]
  rfl

def splitValue :=
  (B.shift u 0).operator a r.k r.back r.refInv r.g r.b r.dt (B.mixed u)
    (B.c u) (B.dc u 0) r.u r.du

def coord (x y : Space X) :=
  B.splitValue u r a (shear (B.s u) x) (shear (B.s u) y)

theorem agrees (x y : Space X) :
    B.coord u r a ((B.shift u 0).J x) ((B.shift u 0).J y) =
      B.splitValue u r a x y := by
  change B.splitValue u r a (shear (B.shift u 0).β _) (shear (B.shift u 0).β _) = _
  rw [Shift.shear_J,Shift.shear_J]

theorem matches_classical (s : ∀ x y, B.dd x y = B.dd y x)
    (m : r.back.Metric r.refInv) (n : r.g.Metric r.b) (x y : Space X) :
    B.coord u r a x y = (B.raw u v r).expression a x y := by
  rw [coord,splitValue,←B.operator u v,Shift.operator_classical _ _ _ _ _ _ _ _ _ _ _ _
    (B.shift_sym u v s) m n]
  change residual a _ _ _ _ _ _ _ _ ((B.shift u v).J (shear (B.shift u v).β x))
    ((B.shift u v).J (shear (B.shift u v).β y)) = _
  have j (x : Space X) : (B.shift u v).J (shear (B.shift u v).β x) = x :=
    (B.shift u v).J.apply_symm_apply x
  rw [j,j]
  rfl
end Coefficient
end Weak

end Ricci5.Kummer.Residual
