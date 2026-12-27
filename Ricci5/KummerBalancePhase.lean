import Ricci5.KummerBalanceAdapted
import Ricci5.KummerBalanceScale

/-! # Material shift determined by the two-jet of the axial phase -/
set_option maxHeartbeats 900000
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

structure Pulse (X I : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  vector : I → Data (Space X) X
  slope : I → ℝ
  bend : I → ℝ
  speed : I → ℝ

namespace Pulse
variable (P : Pulse X I)

def axial (i : I) : Data (Space X) ℝ :=
  ⟨P.slope i,P.bend i • q,0,0⟩

def total : Data (Space X) X :=
  (Data.total fun i => (P.vector i).scale (P.axial i)).neg

def spatial : Shift X := (P.total.x,P.total.d,P.total.dd)

def temporal := P.total.t

def motion := -∑ i, P.speed i • (P.vector i).x
def motionD := -∑ i, P.speed i • (P.vector i).d
def extra := ∑ i, P.bend i • (P.vector i).x
def extraD := ∑ i, P.bend i • (P.vector i).d

theorem horizontal (x : Space X) :
    P.spatial.d x = -(∑ i, P.slope i • (P.vector i).d x) - q x • P.extra := by
  simp only [spatial,total,Shift.d,extra,Data.neg,neg_apply,Data.total,sum_apply,Data.scale,
    bundle_apply,axial,smul_apply,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,
    smul_eq_mul,mul_comm]
  abel

theorem mixed (x y : Space X) :
    P.spatial.dd x y = -(∑ i, (P.slope i • (P.vector i).dd x y +
      P.bend i • q x • (P.vector i).d y)) - q y • P.extraD x := by
  simp only [spatial,total,Shift.dd,extraD,Data.neg,neg_apply,Data.total,sum_apply,Data.scale,
    bundle2_apply,axial,smul_apply,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,
    smul_eq_mul,mul_comm,zero_apply,zero_smul,add_zero]
  abel

theorem sym (s : ∀ i x y, (P.vector i).dd x y = (P.vector i).dd y x) :
    P.spatial.Sym := by
  intro x y
  simp only [P.mixed,extraD,sum_apply,smul_apply,s,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,
    mul_comm]
  abel

end Pulse

end Ricci5.Balance
