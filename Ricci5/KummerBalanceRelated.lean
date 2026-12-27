import Ricci5.KummerBalanceRegular
import Ricci5.KummerBalanceTerms

/-! # Removal of the acceleration does not differentiate the phase Hessian -/
set_option maxHeartbeats 900000
set_option maxRecDepth 1200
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

theorem shear_sum (L : Shift X) (D E F : X) (x y : Space X)
    (h : D = E - q x • F) :
    q y • up E = q y • up D + L.raw.A (along F x y) := by
  rw [h,Shift.raw_A,along_apply,shear_apply]
  simp only [map_sub,map_smul,q_up,smul_zero,zero_smul,add_zero,smul_sub,sub_add_cancel]

theorem related {η : Shift X} {v : X} {W : Lin (Space X) X} (k : η.β = β.β)
    (d : ∀ x, β.d x = η.d x - q x • v)
    (t : ∀ x y, β.dd x y = η.dd x y - q y • W x) :
    Stripped.Related β.raw η.raw (along v) (alongD W) := by
  refine ⟨fun x y => smul_comm (q y) (q x) (up v),
    fun u x y => smul_comm (q y) (q x) (up (W u)),?_,?_,?_⟩
  · rw [Shift.raw_A,Shift.raw_A,k]
  · exact fun x y => shear_sum β _ _ _ x y (d x)
  intro u x y
  have z : β.raw.B u (along v x y) = 0 := by
    rw [Shift.raw_B,along_apply]
    simp only [map_smul,q_up,smul_zero,zero_smul]
  rw [z,add_zero]
  exact shear_sum β _ _ _ x y (t u x)

theorem Pulse.adjustment (P : Pulse X I) (g : Jet (Space X)) :
    Adjust (P.spatial.coord g) (Stripped.gradient g P.plain.raw)
      (Stripped.second g P.spatial.raw P.plain.raw) (along P.extra) (alongD P.extraD) :=
  (related (β:=P.spatial) (η:=P.plain) rfl P.first P.second).adjust g

end Ricci5.Balance
