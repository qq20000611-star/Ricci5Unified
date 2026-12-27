import Ricci5.KummerB2FiberLaw

/-! # The trace of a corrected mode is constant on the compact connected fibre -/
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

theorem mode_change (i k x) (hx : x ∈ ball (0:X) A.R)
    (e : (Q.cover w).chart i x ∈ (Q.cover w).patch k) (l) :
    B.K c w i l p x = Local.pb ((Q.cover w).Tr i k) (B.K c w k l p) x := by
  have a := Q.vector h b hp d v l
  obtain ⟨r,t⟩ := a.change i k x hx e
  have g := Local.lie_change r (a.smooth i x hx)
    (a.smooth k _ ((Q.cover w).in_image e).1) t
  let T := fun j z => (show Mx from OrthogonalSlice.lieMetric
    (M.fibre c w j p) (B.vector w j l p) z)
  have f j z : B.K c w j l p z = ShiftedSlice.variation (M.fibre c w j) l p z - T j z := rfl
  rw [f,Q.variation_pull h b hp hx e l,Local.pb,Local.pb,f,Matrix.mul_sub,Matrix.sub_mul]
  exact congrArg (_ - ·) g

theorem trace_compatible (l) :
    (Q.cover w).Compatible (fun j => fibreTrace (M.fibre c w j p) (B.K c w j l p)) := by
  intro i k x hx e
  have u := ((Q.vector h b hp d v l).change i k x hx e).1
  have z : B.K c w i l p =ᶠ[𝓝 x] Local.pb ((Q.cover w).Tr i k) (B.K c w k l p) := by
    filter_upwards [(Q.cover w).switch hx e] with y hy
    exact Q.mode_change d v h b hp i k y hy.1 ⟨_,hy.2.1,hy.2.2.1⟩ l
  exact (fibreTrace_change u (U:=B.K c w k l p) z).self_of_nhds

theorem trace_constant [CompactSpace Y] [ConnectedSpace Y] (z : M.RicciFlat U) (l) :
    ∃ t, ∀ i x, x ∈ ball (0:X) A.R →
      fibreTrace (M.fibre c w i p) (B.K c w i l p) x = t := by
  apply (Q.trace_compatible d v h b hp l).constant (g:=fun i => M.fibre c w i p)
  intro i x hx
  have g := d.gauged h ρ v z b w p hp i x hx l
  exact ⟨g.regular,g.trace,g.harmonic⟩

end Geometry
end Marking
end Ricci5.Kummer.AxialGauge
