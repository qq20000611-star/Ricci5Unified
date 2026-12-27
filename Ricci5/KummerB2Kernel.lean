import Ricci5.KummerB2ChartFamily
import Ricci5.KummerB2Curvature
import Ricci5.KummerB2ScalarChange

/-! # Lichnerowicz kernel in every normal frame, and harmonicity of the trace -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g T : X → Mx} {x q : X} {F : X → X}

open Ricci5.PeriodMoments.PeriodForm

open Bochner (scalarLap)

/-- The Lichnerowicz equation in normal coordinates using actual second derivatives. -/
def Lich (g T : X → Mx) (x : X) :=
  lap (RM g x) (T x) (fun i => second g T x i i) = 0

structure KernelAt (g T : X → Mx) (x : X) : Prop where
  frame : ∃ F, NormalChart g x F
  all : ∀ F, NormalChart g x F → Lich (pb F g) (pb F T) 0

structure Gauged (g T : X → Mx) (x : X) : Prop where
  deform : Deform g T x
  gauge : ∀ᶠ y in 𝓝 x, bianchi g T y = 0

theorem NormalChart.change [FlatShape] (c : NormalChart g x F) (r : RegularAt g x) :
    MetricChangeAt (pb F g) g F 0 :=
  Local.change (c.smooth.self_of_nhds.of_le (by simp)) c.unit (by rw [c.center]; exact r)

namespace Gauged
variable (h : Gauged g T x)
include h

theorem regular : RegularAt g x := by
  obtain ⟨_,v⟩ := h.deform
  exact v.reg

theorem symm : (T x)ᵀ=T x := by
  obtain ⟨_,v⟩ := h.deform
  exact v.symm

theorem tensor : MatC ∞ T x := by
  obtain ⟨_,v⟩ := h.deform
  exact v.tensor

theorem trace : ContDiffAt ℝ 2 (fibreTrace g T) x :=
  trace_smooth h.regular (fun i j => (h.tensor i j).of_le (by simp))

variable [FlatShape]

theorem normal (n : Normal g x) : Lich g T x ∧ scalarLap g (fibreTrace g T) x = 0 := by
  obtain ⟨_,v⟩ := h.deform
  have b := n.bianchi_d v.tensor₂ v.hess_symm h.gauge
  have a := v.linearized n
  exact ⟨in_kernel (n.flatRicci v.ricci) (n.commute v.tensor₂)
    v.symm v.hess_symm a b,(n.lap_trace v.tensor₂).trans
      (harmonic_trace_of_linearized v.hess_symm a b)⟩

theorem pull (c : NormalChart g x F) : Gauged (pb F g) (pb F T) 0 := by
  have v : Deform g T (F 0) := by rw [c.center]; exact h.deform
  refine ⟨v.pull c.smooth c.unit,?_⟩
  obtain ⟨_,a⟩ := v
  have k : ∀ᶠ y in 𝓝 (F 0), bianchi g T y = 0 := by rw [c.center]; exact h.gauge
  filter_upwards [(c.change h.regular).near,
    c.smooth.self_of_nhds.continuousAt.eventually (a.near.and k)] with y r b
  have d : EntryDiff T (F y) := fun i j => (b.1.tensor i j).differentiableAt (by simp)
  rw [bianchi_change r d (T:=pb F T) EventuallyEq.rfl,pullForm,b.2,Matrix.mulVec_zero]

theorem kernel : KernelAt g T x :=
  ⟨exists_normal h.regular,fun _ c => ((h.pull c).normal c.normal).1⟩

theorem harmonic : scalarLap g (fibreTrace g T) x = 0 := by
  obtain ⟨F,c⟩ := h.kernel.frame
  have b : MatC 2 T (F 0) := by
    rw [c.center]
    exact fun i j => (h.tensor i j).of_le (by simp)
  have u := ((h.pull c).normal c.normal).2
  rw [trace_lap_pull (c.change h.regular) b,c.center] at u
  exact u
end Gauged

end Local
end Ricci5.Kummer.AxialGauge
