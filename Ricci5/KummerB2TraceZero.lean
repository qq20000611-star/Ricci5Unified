import Ricci5.KummerB2TraceConstant
import Ricci5.KummerB2FixedVolume

/-! # Fixed volume and Stokes eliminate the constant trace -/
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

variable [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
  (z : M.RicciFlat U) {V₀ : ℝ} (pos : 0 < V₀)
  (same : ∀ w p, p ∈ U.dom w → (∫ y, P.J c w p y ∂P.μ w) = V₀)
include z pos same

theorem trace_zero (l i x) (hx : x ∈ ball (0:X) A.R) :
    fibreTrace (M.fibre c w i p) (B.K c w i l p) x = 0 := by
  obtain ⟨t,e⟩ := Q.trace_constant d v h b hp z l
  let g := fun j => M.fibre c w j p
  let W := fun j => B.vector w j l p
  let F := Cover.read (site:=P.site w) (Cover.div g W)
  have a := Q.vector h b hp d v l
  have s := P.integral_J h b w p hp
  have div : (∫ y, F y * P.J c w p y ∂P.μ w) = 0 :=
    a.stokes (Q.new_volume c w p hp) s
  have id y : qd (P.J c) l w p y =
      (t/2) * P.J c w p y + F y * P.J c w p y := by
    have u : 0 ∈ ball (0:X) A.R := mem_ball_self A.pos
    have f := trace_mode (M:=M.fibre c w (P.site w y)) (V:=B.vector w (P.site w y))
      (a.reg _ _ u) l (fun k =>
        (contDiffAt_pi.mp (a.smooth _ _ u) k).differentiableAt (by norm_num))
    have q : fibreTrace (g (P.site w y))
        (ShiftedSlice.variation (M.fibre c w (P.site w y)) l p) 0 - 2 * F y = t :=
      f.symm.trans (e _ _ u)
    rw [P.first_variation h b w p hp]
    change (1/2) * fibreTrace (g (P.site w y)) _ _ * _ = _
    rw [← q]
    ring
  have u := P.integral_zero h b same w p hp l
  simp_rw [id] at u
  rw [integral_add (s.const_mul _) (a.integrable s),integral_const_mul,div,
    same w p hp,add_zero] at u
  have j : t = 0 := by
    have eq := (mul_eq_zero.mp u).resolve_right pos.ne'
    linarith
  exact (e i x hx).trans j

end Geometry
end Marking
end Ricci5.Kummer.AxialGauge
