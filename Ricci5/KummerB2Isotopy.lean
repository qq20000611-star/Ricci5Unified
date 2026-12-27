import Ricci5.KummerB2Moving

/-! # First variation under a smooth family of fibre coordinates -/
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
variable {g h T : X → Mx} {x q : X} {F : X → X}

variable {R : Maps} {f : Family}

/-- A change of the source coordinates in a moving marking, relative
to its value at time zero. The generator is defined by differentiation. -/
structure Isotopy (R : Maps) (x : X) : Prop where
  charts : Charts R x
  origin : R 0 = id

def generator (R : Maps) (y : X) := deriv (fun s => R s y) 0

namespace Isotopy
variable (r : Isotopy R x)
include r

theorem near : ∀ᶠ y in 𝓝 x, Isotopy R y := by
  filter_upwards [TX_at (eventually_eventually_nhds.mpr r.charts.smooth)] with y h
  exact ⟨⟨h,by rw [r.origin,jac_id,det_one]; exact isUnit_one⟩,r.origin⟩

theorem component (i : IX) : Smooth (fun t y => R t y i) (0,x) :=
  r.charts.smooth.mono fun _ h => contDiffAt_pi.mp h.snd i

theorem rate : HasDerivAt (fun s => R s x) (generator R x) 0 :=
  ((show ContDiffAt ℝ ∞ (fun s => R s x) 0 from contDiffAt_pi.mpr fun i =>
    (r.component i).time).differentiableAt (by simp)).hasDerivAt

theorem entry (i : IX) : HasDerivAt (fun s => R s x i) (generator R x i) 0 :=
  (ContinuousLinearMap.proj i : X →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 r.rate

theorem smooth : ContDiffAt ℝ ∞ (generator R) x := by
  apply contDiffAt_pi.mpr
  intro i
  exact (r.component i).temporal.fixed.congr_of_eventuallyEq
    (r.near.mono fun _ h => (h.entry i).deriv.symm)

theorem jac_rate (i j) :
    HasDerivAt (fun s => jac (R s) x i j) (jac (generator R) x i j) 0 :=
  (r.component i).has_space (v:=fun y => generator R y i) (r.near.mono fun _ h => h.entry i) j

theorem transport (a : Vary g T f x) (i j) :
    HasDerivAt (fun s => f s (R s x) i j)
      (T x i j + ∑ k, generator R x k * D (fun y => g y i j) k x) 0 := by
  have h := a.smooth i j
  have d := (h.at_point.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ((hasDerivAt_id' (0:ℝ)).prodMk r.rate) (by rw [r.origin]; rfl)
  let L := fderiv ℝ (fun z : TX => f z.1 z.2 i j) (0,x)
  have e : L (1,0) = T x i j :=
    h.along_t.symm.trans (a.velocity.self_of_nhds i j).deriv
  have p k : L (0,Pi.single k 1) = D (fun y => g y i j) k x := by
    rw [← a.base]
    exact (h.along_x k).symm
  apply d.congr_deriv
  change L (1,generator R x) = _
  rw [show ((1:ℝ),generator R x) = ((1:ℝ),(0:X)) + (0,generator R x) by simp,map_add,e]
  let B : X →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ ℝ X)
  change _ + B (generator R x) = _
  rw [expansion B]
  simp only [smul_eq_mul,show ∀ k, B (Pi.single k 1) = _ from p]

end Isotopy

end Local
end Ricci5.Kummer.AxialGauge

