import Ricci5.KummerB2Vertical
import Ricci5.KummerB2Periodic
import Ricci5.KummerB2Controls

/-! # Joint conclusion of the axial Bianchi gauge theorem -/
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

variable {B : M.Correction U} {V₀ : ℝ}

structure Along (B : M.Correction U) (c : Ω → Param m → ℝ)
    (w : Ω) (f : Param 2 → Param m) (u : Param 2) : Prop where
  dual : ∀ z b, M.Equation c w f u z b ↔ b = B.dual c w f u z
  lower : ∀ z i x, x ∈ ball (0:X) A.R →
    lowerField (M.fibre c w i (f u)) (pathLift (B.vector w i) f u z) x =
      M.cov w i (B.dual c w f u z) x
  exact_defect : ∀ i x, x ∈ ball (0:X) A.R →
    Axis.Exact (M.fibre c w i) (B.vector w i) f u x
  first : ∀ i x, x ∈ ball (0:X) A.R → ∀ z,
    TTKernel (M.fibre c w i (f u)) (pathTensor (B.K c w i) f u z) x
  heat : ∀ i x, x ∈ ball (0:X) A.R →
    TTKernel (M.fibre c w i (f u))
      (Axis.linear (M.fibre c w i) (B.vector w i) f u) x

structure Conclusion (Q : Geometry P) (B : M.Correction U)
    (c : Ω → Param m → ℝ) (V₀ : ℝ) : Prop where
  factor : Scalar U a c
  volume : ∀ w p, p ∈ U.dom w → (∫ y, P.J c w p y ∂P.μ w) = V₀
  volume_law : ∀ w p, p ∈ U.dom w →
    (Q.cover w).Volume (fun i => M.fibre c w i p) (P.μ w) (P.J c w p)
  metric : ∀ j k, Mixed U A.R (fun w p i x => M.H c w p i x j k)
  inverse : ∀ j k, Mixed U A.R (fun w p i x => (M.H c w p i x)⁻¹ j k)
  decay : ∀ l j k, Rated U A.R (profile a M.s) (fun w p i x => M.changeH c l w p i x j k)
  ricci : ∀ w p, p ∈ U.dom w → ∀ i x, x ∈ ball (0:X) A.R →
    Local.RF (M.fibre c w i p) x
  equation : ∀ w p, p ∈ U.dom w → ∀ i x, x ∈ ball (0:X) A.R →
    GaugeEquation (M.fibre c w i) (B.vector w i) p x
  vertical : ∀ w p, p ∈ U.dom w → ∀ l, Q.Vertical c w p (fun i => B.vector w i l p)
  unique : ∀ w p, p ∈ U.dom w → ∀ l Z, Q.Vertical c w p Z →
    (∀ i x, x ∈ ball (0:X) A.R →
      roughOne (M.fibre c w i p) (lowerField (M.fibre c w i p) (Z i)) x =
      bianchi (M.fibre c w i p) (ShiftedSlice.variation (M.fibre c w i) l p) x) →
    ∀ i x, x ∈ ball (0:X) A.R → Z i x = B.vector w i l p x
  smooth : ∀ l j, Mixed U A.R (fun w p i x => B.vector w i l p x j)
  modes : ∀ w p, p ∈ U.dom w → ∀ l i x, x ∈ ball (0:X) A.R →
    TTKernel (M.fibre c w i p) (B.K c w i l p) x
  estimates : ∀ ν ∈ Ioo (0:ℝ) 2, Estimates B c a ν
  paths : ∀ w f u, Admissible U w f u → Along B c w f u
  periodic : ∀ w f τ, (∀ u, Admissible U w f u) → M.PeriodicMetric c w f τ → Periodic B c w f τ
  monodromy : ∀ T w w' f f' u u', Admissible U w f u → Admissible U w' f' u' →
    M.Matches c T w w' f f' u u' → ∀ i k F x, M.Link c T w w' f f' u u' i k F x →
    Descends B c w w' f f' u u' i k F x

end Marking
end Ricci5.Kummer.AxialGauge
