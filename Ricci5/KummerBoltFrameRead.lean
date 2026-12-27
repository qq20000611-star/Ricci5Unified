import Ricci5.KummerBoltFramePartition

/-! # General criterion for polar regularity of affine tensor components -/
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

variable {F : Probe} {j : Fin 4}

def Smooth (n : ℕ) (F : Probe) : Prop :=
  ∀ d i j, ContDiff ℝ n (fun z : C2 × (Fin 4 → C2) => F d z.1 z.2 i j)

def Agrees (a : ℝ) (F : Probe) (Z : FrameJet.Field) : Prop :=
  ∀ x ∈ chart a, ∀ d, inspect F d (x 0) (ALE.fromEuler a x) = Z x

theorem raw_eq (m : u ∈ regularBox a) (h : Agrees a F Z) (d : Bool) :
    raw F d a (normalPoint a u) = Z (coords u) := by
  have e : normalR a (normalPoint a u 0) = coords u 0 := normalR_S m.1.le
  rw [raw,e,normal_eq m.1]
  exact h _ ⟨m.1,m.2.1⟩ d

variable [FlatShape]

theorem raw_smooth (ha : 0 < a) (g : Smooth n F) (k : den d x ≠ 0) :
    ContDiffAt ℝ n (fun y => raw F d a y i j) x := by
  have l : den d (normal a x) ≠ 0 := k
  have q : 0 < normalR a (x 0) := by unfold normalR; positivity
  have m := (normal_smooth ha).contDiffAt (x:=x)
  have f : ContDiffAt ℝ ∞ (fun z : Space4 => normalR a (z 0)) x := by unfold normalR; fun_prop
  have p : ContDiffAt ℝ ∞ (fun z : Space4 => fun i =>
      vector d (normalR a (z 0)) (normal a z) (Spatial.unit i)) x :=
    contDiffAt_pi.mpr fun i => by
      have b := smooth_vector l q (Spatial.unit i)
      have c := ContDiffAt.comp x b (f.prodMk m)
      exact c
  exact (g d i j).contDiffAt.comp x ((((smooth_point l).comp x m).prodMk p).of_le (by simp))

def represent (ha : 0 < a) (g : Smooth n F) (h : Agrees a F Z) :
    NormalMatrix a Z n where
  val := result F a
  smooth i j := contDiff_iff_contDiffAt.mpr fun _ => paste fun _ k => raw_smooth ha g k
  agrees u m := by
    rw [result,raw_eq m h,raw_eq m h,←add_smul,add_sub_cancel,one_smul]
  phi s _ t _ q _ := (phi s t q).result_eq _ _
  psi s _ t _ p _ := (psi s t p).result_eq _ _

end Ricci5.BoltFrame
