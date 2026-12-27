import Ricci5.KummerB2Exact

/-! # From the geometric hypotheses to all local paths -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

/-- A derived theorem about the normalized family on every transverse ball. -/
structure Solved {a : Ω → ℝ} {ν : ℝ} (B : M.Correction U) (c : Ω → Param m → ℝ) where
  metric : M.SmoothMetric U
  scalar : Scalar U a c
  bounds : B.Bounds a ν
  radii : Radii a M.s
  exponent_pos : 0 < ν
  rf : M.RicciFlat U
  tt : ∀ w p, p ∈ U.dom w → ∀ l i x, x ∈ ball (0:X) A.R →
    TTKernel (M.fibre c w i p) (B.K c w i l p) x

variable {B : M.Correction U}

namespace Solved
variable (s : Solved (a:=a) (ν:=ν) B c)
    {w : Ω} {P : Param 2 → Param m} {u : Param 2} {i : ι} {x : X}
    (sm : ContDiffAt ℝ 3 P u) (hp : P u ∈ U.dom w) (hx : x ∈ ball (0:X) A.R)
include s hp hx

theorem regular (sm : ContDiffAt ℝ 3 P u) :
    FamilyRegular (M.fibre c w i) (B.vector w i) P u x := by
  refine ⟨?_,?_,?_,contDiffAt_pi.mp sm⟩
  · filter_upwards [((U.opens w).prod isOpen_ball).mem_nhds (x:=(P u,x)) ⟨hp,hx⟩] with z hz
    exact s.scalar.fibre_pos w _ hz.1 i _ hz.2
  · exact fun j k => (s.scalar.fibre_jets s.metric w i (P u,x) ⟨hp,hx⟩ j k).of_le (by simp)
  · exact fun l k => ((s.bounds.mixed s.metric s.radii s.exponent_pos l k).joint
      w i (P u,x) ⟨hp,hx⟩).of_le (by simp)

theorem tr : TraceFreeNear (M.fibre c w i) (B.vector w i) (P u) x := by
  filter_upwards [((U.opens w).prod isOpen_ball).mem_nhds (x:=(P u,x)) ⟨hp,hx⟩] with z hz
  exact fun l => (s.tt w _ hz.1 l i _ hz.2).trace

variable [FlatShape]
include sm

theorem exact_path : Axis.Exact (M.fibre c w i) (B.vector w i) P u x :=
  Axis.identities (s.regular hp hx sm) (s.tr hp hx)
    (B.gauge s.scalar s.metric w _ hp _ _ hx) (s.rf.physical s.scalar w _ hp _ _ hx)

theorem linear : TTKernel (M.fibre c w i (P u))
    (Axis.linear (M.fibre c w i) (B.vector w i) P u) x :=
  Axis.linear_kernel (s.regular hp hx sm) (fun l => s.tt w _ hp l i x hx)

theorem path (j) : TTKernel (M.fibre c w i (P u)) (pathTensor (B.K c w i) P u j) x :=
  Axis.path_kernel (s.regular hp hx sm) (fun l => s.tt w _ hp l i x hx) j
end Solved

end Marking
end Ricci5.Kummer.AxialGauge
