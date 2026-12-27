import Ricci5.KummerBalanceDrift
import Ricci5.KummerBalanceSubstitution

/-! # Reference connection with the axial acceleration removed at the source -/
set_option maxHeartbeats 150000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual Kummer.AxisHeat
open HeatJet (Row Square form)
open Bochner hiding christ
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g f : Jet (Space X)} {b d : Sharp (Space X)} {dt : Form (Space X)} {A : Square}
  {a : Frame (Space X) Ix} {B M H : Ix → Ix → HeatJet.Jet A}
  {β : Shift X} {τ c : X} {dc : Lin (Space X) X} {u : Space X} {du : Lin (Space X) (Space X)}
  {i j k : Ix}

variable {I : Type*} [Fintype I]
open Parametrix Upgrade
variable {J : Type*} {Q : AtlasHeat.Coeff J} {T α : ℝ} {z : Y} {ξ : I → Field}
  {Z : I → Ix → Field} {w : Ix → Field} {m : Ix → Ix → Field}

open AtlasHeat (ds)
open HeatJet (code ph frame symbol)
variable {P : Pulse X I}

def along (v : X) : Bi (Space X) (Space X) :=
  (q.smulRight (q.smulRight (up v))).flip

def alongD (D : Lin (Space X) X) : Tri (Space X) (Space X) :=
  bundle (fun t => along (D t))
    (by intro p z; apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro y
        change q y • q x • up (D (p+z)) = q y • q x • up (D p) + q y • q x • up (D z)
        simp only [map_add,smul_add])
    (by intro p z; apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro y
        change q y • q x • up (D (p • z)) = p • q y • q x • up (D z)
        rw [map_smul,map_smul,smul_comm (q x) p,smul_comm (q y) p])

omit [FiniteDimensional ℝ X] in
theorem along_apply (v : X) (x y : Space X) :
    along v x y = q y • q x • up v := rfl

theorem alongD_apply (D : Lin (Space X) X) (t : Space X) : alongD D t = along (D t) := rfl

namespace Pulse
variable (P : Pulse X I)

def plain : Shift X :=
  (P.spatial.β,-∑ i, P.slope i • (P.vector i).d,
    -(∑ i, (P.slope i • (P.vector i).dd + P.bend i • q.smulRight (P.vector i).d)))

theorem first (x : Space X) :
    P.spatial.d x = P.plain.d x - q x • P.extra := by
  rw [P.horizontal]
  simp only [plain,Shift.d,neg_apply,sum_apply,smul_apply]

theorem second (x y : Space X) :
    P.spatial.dd x y = P.plain.dd x y - q y • P.extraD x := by
  rw [P.mixed]
  simp only [plain,Shift.dd,neg_apply,sum_apply,smul_apply,add_apply,ContinuousLinearMap.smulRight_apply]

end Pulse

end Ricci5.Balance
