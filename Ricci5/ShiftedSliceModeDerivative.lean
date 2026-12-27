import Ricci5.ShiftedSliceIdentification

/-! The spatial derivative and quadratic term use the actual chart
inverse. Neither one is supplied as an input of the expansion. -/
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

theorem Marked.strain_d (H : Marked F M V P u q)
    (ph : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (a : ∀ A i j, DifferentiableAt ℝ (fun p => modes M V A p q i j) (P u))
    (i j : Fin d) :
    D (fun y => S (F (u 1)) y i j) 0 (insertSlice (u 0) q) =
      D (fun y => pathTensor (modes M V) P y 0 q i j) 0 u := by
  have w : DifferentiableAt ℝ (fun y => pathTensor (modes M V) P y 0 q i j) u :=
    lift_diff (V:=fun A p x => modes M V A p x i) ph j (fun A => a A i j) 0
  apply compare_axial (strain_diff H.point.regular i j) w
  filter_upwards [H.along 0] with z t
  have e := t.strain
  rw [coordLine_eq,coordLine_other u (show (1 : Fin 2)≠0 by decide)] at e
  exact congrArg (fun m => m i j) e

theorem Marked.material_strain (H : Marked F M V P u q)
    (ph : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (a : ∀ A i j, DifferentiableAt ℝ (fun p => modes M V A p q i j) (P u))
    (i j : Fin d) :
    material (F (u 1)) (S (F (u 1))) (insertSlice (u 0) q) i j =
      D (fun y => pathTensor (modes M V) P y 0 q i j) 0 u -
      lieMetric (pathTensor (modes M V) P u 0) (pathLift V P u 0) q i j := by
  have r : (fun y => S (F (u 1)) (insertSlice (u 0) y)) =ᶠ[𝓝 q]
      pathTensor (modes M V) P u 0 := H.fibre.mono fun _ h => h.strain
  rw [material_eq H.point.regular (strain_diff H.point.regular),H.strain_d ph a,
    lie_germ r H.beta]

theorem Marked.square (H : Marked F M V P u q) :
    ShiftedSlice.square (F (u 1)) (insertSlice (u 0) q) =
      pathTensor (modes M V) P u 0 q *
        ((M (P u) q)⁻¹ * pathTensor (modes M V) P u 0 q) := by
  have b : tangents (F (u 1) (insertSlice (u 0) q))=M (P u) q := H.point.metric
  rw [ShiftedSlice.square,raised,H.strain,b]

theorem Marked.lift_data (H : Marked F M V P u q)
    (ph : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (w : ∀ A k, DifferentiableAt ℝ (fun p => V A p q k) (P u))
    (v : OrthogonalSlice.tangential χ (u 0) =ᶠ[𝓝 q] pathLift V P u 1)
    (z : ∀ᶠ r in 𝓝 (u 0), ∀ k : Fin d,
      χ (insertSlice r q) k.succ=pathLift V P (coordLine u 0 r) 1 q k) :
    LiftData F χ V P u q s := by
  refine ⟨ph,w,H.point.spatial,H.beta,v,?_,z⟩
  filter_upwards [(H.along 1).filter_mono nhdsWithin_le_nhds] with r t
  have b := t.point.shift
  rw [coordLine_eq,coordLine_other u (show (0 : Fin 2)≠1 by decide)] at b
  exact b

end Ricci5.LocalMetric.ShiftedSlice
