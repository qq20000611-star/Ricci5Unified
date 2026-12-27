import Ricci5.SliceActualLapse
import Ricci5.SliceHorizontalResidual
import Ricci5.AdaptedGeometry

/-! Restrict the actual Ricci evolution in the fixed coordinate
atlas to a slice. The coordinates need be orthogonal only at the
observation time. The initial time uses a right derivative. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.OrthogonalSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {N : CoordinateSpace (d+1) → ℝ} {x : CoordinateSpace (d+1)}

theorem axial_strain_eq {z : ℝ} {p : CoordinateSpace d}
    (h : Block g N (insertSlice z p)) :
    axialStrain g z p=strain g (insertSlice z p) := by
  have sh : restrictedShift g z =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [(insertSlice_smooth z).continuous.continuousAt.eventually h.near] with y a
    exact (no_shift a.regular.at_point a.cross.self_of_nhds).1
  have e (k i : Fin d) : D (fun y => restrictedShift g z y k) i p=0 := by
    have a : (fun y => restrictedShift g z y k) =ᶠ[𝓝 p] (fun _ => (0:ℝ)) :=
      sh.mono fun y b => congrFun b k
    rw [partial_germ_eq a,partialDeriv_const]
  have b : restrictedShift g z p=0 := sh.self_of_nhds
  ext i j
  simp [axialStrain,lieShift,strain,e,b]

def intrinsicRate (g : Space5 → MetricMatrix) (z : ℝ) (p : CoordinateSpace 4)
    (i j : Fin 4) :=
  let x := insertSlice z p
  let n := fun y => lapse (g y)
  (-2:ℝ)*fibreRicci (induced g z) p i j
    + (D (fun y => strain g y i j) 0 x - square g x i j)/n x^2
    + (trace (raised g x)/(2*n x^2)-D n 0 x/n x^3)*strain g x i j
    + 2*hessian (induced g z) (fun y => n (insertSlice z y)) p i j/n x

theorem actual_rate {g : Space5 → MetricMatrix} {z : ℝ} {p : CoordinateSpace 4}
    (r : RegularAt g (insertSlice z p))
    (c : ∀ᶠ y in 𝓝 (insertSlice z p), ∀ i : Fin 4, g y 0 i.succ=0) (i j : Fin 4) :
    -2*ricci g (insertSlice z p) i.succ j.succ=intrinsicRate g z p i j := by
  rw [neg_mul,ricci_five (actual_block r c)]
  unfold intrinsicRate
  ring

open Set
theorem evolution {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X] {T : ℝ}
    (F : ChartRicciFlow X T) (b : X) {t z : ℝ} {p : CoordinateSpace 4}
    (ht : t∈Ico 0 T) (hx : insertSlice z p∈(chartAt Space5 b).target)
    (c : ∀ᶠ y in 𝓝 (insertSlice z p), ∀ i : Fin 4, F.metric b t y 0 i.succ=0) (i j : Fin 4) :
    HasDerivWithinAt (fun s => induced (F.metric b s) z p i j)
      (intrinsicRate (F.metric b t) z p i j) (Ico 0 T) t := by
  rw [← actual_rate (F.regular_spatial_chart b ht hx) c i j]
  exact F.evolution b t ht _ hx i.succ j.succ

end Ricci5.LocalMetric.OrthogonalSlice
