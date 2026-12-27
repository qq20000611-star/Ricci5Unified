import Ricci5.KummerPanelReadings

/-! # The finite-dimensional square constrained problem on the physical atlas -/
set_option maxHeartbeats 380000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Panel

open Kummer Kummer.AxisHeat Kummer.Main
open ProductAtlas AtlasHeat Parametrix
open AxialFamily Outside
variable [FlatShape] {s : Setup} {l t r T M : ℝ} {H : Setup.Triple}
  {U F : Tensor} {n : ℕ} {f : BaseMetric.Path}

open SliceHeat

namespace Stage
variable {i : Stage s} {v : Modes n} {D : Tensor}

open Weighted Cylinder
variable {K : Type} {a : Scope i K}

def Scope.problem (a : Scope i K) (n : ℕ) :
    Weighted.Problem FiveManifold J G (Modes n) K s.p.α where
  size := i.size
  T := i.T
  time := i.cut.pos
  D := i.valid.atlas
  compatible := i.valid.compatible
  R := CapWrite.reaction AxialFamily.fits i.path i.T
  linear := i.valid.feedback
  action := act
  symmetry := i.valid.equivariant
  drive := i.pulse n
  valid v := i.valid.source_iff.mpr (i.pulse_source v).regular
  invariantDrive v := ProductAtlas.symmetric_iff.mp (Outside.symmetric _ _ _ v)
  sample := i.test n
  observe := a.read
  smooth U h := a.smooth U (i.valid.strong_iff.mp h)
  finite U h := a.finite U (i.valid.strong_iff.mp h)
  source := a.data
  trivial := a.trivial
  scale _ _ := a.scale

theorem Scope.answered (h : a.data F M) (k : (a.problem n).Solves v U F) : i.Reply F v U :=
  ⟨h.1,k.symmetry,k.equation,k.zero⟩

theorem Scope.solution (h : a.data F M) {B : ℝ}
    (w : (a.problem n).SolutionBound F B) :
    ∃ v : Modes n, ∃ U, i.Reply F v U ∧ ‖v‖ ≤ B ∧ a.bound U B := by
  obtain ⟨v,U,p,z,e,l,u⟩ := w
  have q : i.valid.atlas.Solves (F + i.pulse n v + CapWrite.reaction AxialFamily.fits i.path i.T U) U := e
  have j := i.valid.solves_iff.mp q
  exact ⟨v,U,⟨h.1,p,i.valid.equation_iff.mpr ⟨z,j⟩,l⟩,u.1,u.2⟩

end Stage

end Ricci5.Panel
