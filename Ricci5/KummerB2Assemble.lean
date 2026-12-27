import Ricci5.KummerB2Conclusion

/-! # One normalization and one gauge for all weights -/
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

variable [FlatShape]

theorem Solved.along (s : Solved (a:=a) (ν:=ν) B c) (sep : M.Separated)
    {w f u} (e : Admissible U w f u) : Along B c w f u :=
  ⟨s.unique e.smooth e.mem sep,B.path_lower c w f u,
    fun _ _ h => s.exact_path e.smooth e.mem h,
    fun _ _ h => s.path e.smooth e.mem h,fun _ _ h => s.linear e.smooth e.mem h⟩

variable [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] [OpensMeasurableSpace Y]

theorem Geometry.assemble (Q : Geometry P) (sep : M.Separated)
    (glue : M.Glue) (h : M.Inputs U a) (z : M.RicciFlat U) (v : 0 < V₀)
    (bound : ∀ ν ∈ Ioo (0:ℝ) 2, B.Bounds a ν) :
    Conclusion Q B (P.factor V₀) V₀ := by
  have b := P.scalar h v
  have vol : ∀ w p, p ∈ U.dom w → (∫ y, P.J (P.factor V₀) w p y ∂P.μ w) = V₀ :=
    P.normalized v
  have tt w p (hp : p ∈ U.dom w) :=
    Q.tt_kernel (bound 1 (by constructor <;> norm_num)) (by norm_num)
      h.metric b hp z v vol
  let all (ν : ℝ) (hν : ν ∈ Ioo (0:ℝ) 2) : Solved (a:=a) (ν:=ν) B (P.factor V₀) :=
    ⟨h.metric,b,bound ν hν,ρ,hν.1,z,tt⟩
  let s := all 1 (by constructor <;> norm_num)
  exact ⟨b,vol,Q.new_volume _,b.entries h.metric,b.inverses h.metric,b.retains h ρ,
    z.physical b,B.gauge b h.metric,fun _ _ hp => Q.vertical s hp,
    fun _ _ hp l _ d => Q.unique_field s hp glue sep l d,s.field_uniform,tt,
    fun ν d => (all ν d).estimates h d.2,fun _ _ _ e => s.along sep e,
    fun _ _ _ => s.periodic sep,fun _ _ _ _ _ _ _ j k e _ _ _ _ r => descent s j k e sep r⟩

theorem inside (Q : Geometry P) (sep : M.Separated) (glue : M.Glue)
    (h : M.Inputs U a) (z : M.RicciFlat U) (v : 0 < V₀)
    (small : M.Inside U S) (inv : A.Solvable S) :
    ∃ B : M.Correction U, Conclusion Q B (P.factor V₀) V₀ := by
  obtain ⟨B⟩ := small.correction inv glue Q.changes h ρ
  exact ⟨B,Q.assemble sep glue h z v fun _ k => B.bound small inv glue h ρ k⟩

end Marking
end Ricci5.Kummer.AxialGauge
