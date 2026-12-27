import Ricci5.KummerB2TraceZero

/-! # Exact transverse-traceless Lichnerowicz modes -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

structure TTKernel (g T : X → Mx) (x : X) : Prop where
  smooth : Local.MatC ∞ T x
  symmetric : (T x)ᵀ = T x
  trace : fibreTrace g T x = 0
  transverse : fibreDiv g T x = 0
  kernel : Local.KernelAt g T x


variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

open MeasureTheory
open Schauder.SecondOrder.Change
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {ρ : Radii a M.s}
  {P : M.Volumes U ρ Y}

namespace Geometry
variable (Q : Geometry P)

variable {B : M.Correction U} {w : Ω} {p : Param m} [FlatShape]
  (d : B.Bounds a ν) (v : 0 < ν) (h : M.SmoothMetric U) (b : Scalar U a c)
  (hp : p ∈ U.dom w)
include Q d v h b hp

variable [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
  (z : M.RicciFlat U) {V₀ : ℝ} (pos : 0 < V₀)
  (same : ∀ w p, p ∈ U.dom w → (∫ y, P.J c w p y ∂P.μ w) = V₀)
include z pos same

theorem tt_kernel (l i x) (hx : x ∈ ball (0:X) A.R) :
    TTKernel (M.fibre c w i p) (B.K c w i l p) x := by
  have hg := d.gauged h ρ v z b w p hp i x hx l
  have e : fibreTrace (M.fibre c w i p) (B.K c w i l p) =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem (isOpen_ball.mem_nhds hx) (Q.trace_zero d v h b hp z pos same l i)
  refine ⟨hg.tensor,hg.symm,e.self_of_nhds,?_,hg.kernel⟩
  funext j
  have t := congrFun hg.gauge.self_of_nhds j
  rw [bianchi,partial_germ_eq e] at t
  simpa using t

theorem trace_free (i x) (hx : x ∈ ball (0:X) A.R) :
    TraceFreeNear (M.fibre c w i) (B.vector w i) p x := by
  filter_upwards [((U.opens w).prod isOpen_ball).mem_nhds (x:=(p,x)) ⟨hp,hx⟩] with y hy
  exact fun l => Q.trace_zero d v h b hy.1 z pos same l i _ hy.2

end Geometry
end Marking
end Ricci5.Kummer.AxialGauge
