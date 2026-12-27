import Ricci5.KummerBoltFrameSwitch

/-! # Exact periodicity of the complete lifted frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

abbrev Probe := Bool → C2 → (Fin 4 → C2) → Mat4

def inspect (F : Probe) (d : Bool) (r : ℝ) (x : Space4) : Mat4 :=
  F d (point d x) (fun i => vector d r x (Spatial.unit i))

structure Same (x y : Space4) : Prop where
  w : x 0 = y 0
  θ : x 1 = y 1
  φ : phase (x 2) = phase (y 2)
  ψ : phase (x 3) = phase (y 3)

theorem Same.read (e : Same x y) (F : Probe) (d : Bool) (r : ℝ) :
    inspect F d r x = inspect F d r y := by
  have h (d : Bool) : phase (angle d x) = phase (angle d y) := by
    cases d
    · exact e.φ
    exact (ALE.phase_neg _).symm.trans ((congrArg _ e.φ).trans (ALE.phase_neg _))
  have k : point d x = point d y := by
    simp only [point,den,e.w,e.θ,←ALE.phase_neg,ALE.phase_plus,e.ψ,h d]
  simp only [inspect,k,vector,horizontal,fibre,←ALE.phase_neg,ALE.phase_plus,e.ψ,h d]

theorem phase_full : phase (2*Real.pi) = phase 0 := by
  simp [phase,Complex.exp_two_pi_mul_I]

theorem phi (s t q : ℝ) :
    Same (coords (s,t,2*Real.pi,q)) (coords (s,t,0,q)) :=
  ⟨rfl,rfl,phase_full,rfl⟩

theorem psi (s t p : ℝ) :
    Same (coords (s,t,p,2*Real.pi)) (coords (s,t,p,0)) :=
  ⟨rfl,rfl,rfl,phase_full⟩

end Ricci5.BoltFrame
