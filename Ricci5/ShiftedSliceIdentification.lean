import Ricci5.ShiftedSliceModes
import Ricci5.ShiftedSliceLiftData

/-! Both first variations are obtained by differentiating the metric
identity. The axial identity also holds as a germ on the fibre. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric)
variable {V : GaugeFamily d m} {K : TensorFamily d m}

variable {M : MetricFamily d m}
variable {F : ℝ → CoordinateSpace (d+1) → CoordinateMatrix (d+1)}
  {χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
  {dt : CoordinateMatrix (d+1)} {s : Set ℝ}

theorem Marked.slice (H : Marked F M V P u q) :
    induced (F (u 1)) (u 0) =ᶠ[𝓝 q] M (P u) :=
  H.fibre.mono fun _ h => h.point.metric

theorem Marked.beta (H : Marked F M V P u q) :
    restrictedShift (F (u 1)) (u 0) =ᶠ[𝓝 q] pathLift V P u 0 :=
  H.fibre.mono fun _ h => h.point.shift

theorem Marked.strain (H : Marked F M V P u q) :
    S (F (u 1)) (insertSlice (u 0) q) = pathTensor (modes M V) P u 0 q := by
  have h := H.point.regular
  have r (i j : Fin d) :
      DifferentiableAt ℝ (fun y => tangents (F (u 1) y) i j) (insertSlice (u 0) q) :=
    (h.smooth i.succ j.succ).differentiableAt (by norm_num)
  ext i j
  have b : ∀ᶠ z in 𝓝 (u 0), tangents (F (u 1) (insertSlice z q)) i j =
      M (P (coordLine u 0 z)) q i j := by
    filter_upwards [H.along 0] with z t
    have e := t.point.metric
    rw [coordLine_eq,coordLine_other u (show (1 : Fin 2)≠0 by decide)] at e
    exact congrArg (fun m => m i j) e
  have v := compare_axial (w:=fun x => M (P x) q i j)
    (r i j) ((H.point.param i j).comp u H.point.phase) b
  rw [strain_material h]
  dsimp only
  rw [material_eq h r,v]
  change _ - lieMetric (induced (F (u 1)) (u 0)) _ q i j=_
  rw [lie_germ H.slice H.beta]
  exact modes_lift H.point.phase H.point.param H.point.spatial 0 i j

theorem Marked.time (H : Marked F M V P u q)
    (ht : u 1∈s) (a : UniqueDiffWithinAt ℝ s (u 1))
    (r : ∀ i j, HasDerivWithinAt (fun w => F w (insertSlice (u 0) q) i j) (dt i j) s (u 1))
    (v : OrthogonalSlice.tangential χ (u 0) =ᶠ[𝓝 q] pathLift V P u 1)
    (i j : Fin d) :
    dt i.succ j.succ - lieMetric (induced (F (u 1)) (u 0))
      (OrthogonalSlice.tangential χ (u 0)) q i j=pathTensor (modes M V) P u 1 q i j := by
  have b : (fun t => F t (insertSlice (u 0) q) i.succ j.succ) =ᶠ[𝓝[s] (u 1)]
      (fun t => M (P (coordLine u 1 t)) q i j) := by
    filter_upwards [(H.along 1).filter_mono nhdsWithin_le_nhds] with t w
    have e := w.point.metric
    rw [coordLine_eq,coordLine_other u (show (0 : Fin 2)≠1 by decide)] at e
    exact congrArg (fun m => m i j) e
  have w : DifferentiableAt ℝ (fun v => M (P v) q i j) u :=
    (H.point.param i j).comp u H.point.phase
  have d := (line_derivative w 1).hasDerivWithinAt.congr_of_eventuallyEq_of_mem b ht
  rw [← (r i.succ j.succ).derivWithin a,d.derivWithin a,lie_germ H.slice v]
  exact modes_lift H.point.phase H.point.param H.point.spatial 1 i j

end Ricci5.LocalMetric.ShiftedSlice
