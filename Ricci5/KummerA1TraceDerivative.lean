import Ricci5.KummerA1FirstJet

/-! # Tangential and time derivatives of the prescribed first jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem tangent_pd {H : Scalar} (u : d=some 0 ∨ d=none)
    (f : Smooth (cyl S T R) F) (b : EqOn (F ∘ axis) H (cyl S T R))
    (e : z ∈ cyl S T R) : pd d F (axis z) = pd d H z :=
  (trace_pd u f e).symm.trans (pd_congr b d e)

theorem FirstJet.base (h : FirstJet D Z A φ) : EqOn (part φ 0 ∘ axis) Z D := by
  intro z e
  simp [part,h.value z e,axisPt,AxisHeat.e]

theorem FirstJet.off (h : FirstJet D Z A φ) (i : N) :
    EqOn (part φ i.succ ∘ axis) (fun _ => 0) D := by
  intro z e
  simp [part,h.value z e,axisPt,AxisHeat.e]

theorem FirstJet.pd_axis (h : FirstJet (cyl S T R) Z A φ)
    (f : smoothMap (cyl S T R) φ) (u : d=some 0 ∨ d=none) (e : z ∈ cyl S T R) :
    pd d (part φ 0) (axis z) = pd d Z z := tangent_pd u (f.part _) h.base e

theorem FirstJet.pd_off (h : FirstJet (cyl S T R) Z A φ)
    (f : smoothMap (cyl S T R) φ) (u : d=some 0 ∨ d=none)
    (e : z ∈ cyl S T R) (i : N) : pd d (part φ i.succ) (axis z) = 0 := by
  rw [tangent_pd u (f.part _) (h.off i) e,pd_constant]

theorem FirstJet.pd_block (h : FirstJet (cyl S T R) Z A φ)
    (f : smoothMap (cyl S T R) φ) (u : d=some 0 ∨ d=none)
    (e : z ∈ cyl S T R) (i j : N) :
    pd d (jac φ i.succ j.succ) (axis z) = pd d (A i j) z :=
  tangent_pd u ((f.part i.succ).partial (some j.succ))
    (fun _ b => h.normal _ b i j) e

theorem FirstJet.pd_cross (h : FirstJet (cyl S T R) Z A φ)
    (f : smoothMap (cyl S T R) φ) (u : d=some 0 ∨ d=none)
    (e : z ∈ cyl S T R) (i : N) :
    pd d (jac φ 0 i.succ) (axis z) = 0 := by
  have b : EqOn (jac φ 0 i.succ ∘ axis) (fun _ => 0) (cyl S T R) :=
    fun _ v => h.zero _ v i
  rw [tangent_pd (F:=jac φ 0 i.succ) u ((f.part 0).partial (some i.succ)) b e,pd_constant]

end Ricci5.Kummer.AxisChart
