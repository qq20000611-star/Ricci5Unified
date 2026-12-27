import Ricci5.ShiftedSliceModeDerivative

/-! Appendix B2, lines 550 and 590–596. Composition with a marked
family eliminates all mixed derivatives in the mixed component
and leaves the heat term in the span of the parameter modes. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv

theorem marked_defect {m : ℕ}
    {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
    {q : CoordinateSpace 4} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
    {F : ℝ → Space5 → MetricMatrix} {χ : Space5 → Space5}
    {dt : MetricMatrix} {s : Set ℝ} (ht : u 1∈s) (a : UniqueDiffWithinAt ℝ s (u 1))
    (H : Marked F M V P u q)
    (e : ∀ᶠ y in 𝓝 (insertSlice (u 0) q), depth (F (u 1)) y=1)
    (n : ∀ᶠ w in 𝓝[s] (u 1), depth (F w) (insertSlice (u 0) q)=1)
    (r : ∀ i j, HasDerivWithinAt (fun w => F w (insertSlice (u 0) q) i j) (dt i j) s (u 1))
    (v : ∀ᶠ y in 𝓝 (insertSlice (u 0) q), χ y 0=0)
    (c : ∀ i, DifferentiableAt ℝ (fun y => χ y i) (insertSlice (u 0) q))
    (tr : ∀ᶠ y in 𝓝 (insertSlice (u 0) q), trace (raised (F (u 1)) y)=0)
    (dv : ∀ j, divS (F (u 1)) (u 0) q j=0)
    (rf : ∀ i j, OrthogonalSlice.fibreRicci (induced (F (u 1)) (u 0)) q i j=0)
    (ph : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (w : ∀ A k, DifferentiableAt ℝ (fun p => V A p q k) (P u))
    (gauge : OrthogonalSlice.tangential χ (u 0) =ᶠ[𝓝 q] pathLift V P u 1)
    (z : ∀ᶠ t in 𝓝 (u 0), ∀ k : Fin 4,
      χ (insertSlice t q) k.succ=pathLift V P (coordLine u 0 t) 1 q k)
    (dK : ∀ A i j, DifferentiableAt ℝ (fun p => modes M V A p q i j) (P u))
    (xK : ∀ A i j, DifferentiableAt ℝ (fun y => modes M V A (P u) y i j) q) :
    let x := insertSlice (u 0) q
    let G := F (u 1)
    let E := defect G dt χ x
    let K := modes M V
    (∑ j, against (G x) E j * normal (G x) j) = -sizeSq G x/2 ∧
    (∀ j : Fin 4, against (G x) E j.succ =
      ∑ i, M (P u) q i j * mixedFirst V P u q i) ∧
    (∀ i j : Fin 4, E i.succ j.succ =
      (∑ A, K A (P u) q i j * heat P u A) +
        axialQuadratic V K P u q (M (P u) q)⁻¹ i j) ∧
    scalar G x= -sizeSq G x/4 := by
  have L := H.lift_data (s:=s) ph w gauge z
  have b : ∀ᶠ t in 𝓝[s] (u 1), (F t (insertSlice (u 0) q)).PosDef ∧
      depth (F t) (insertSlice (u 0) q)=1 := by
    filter_upwards [(H.along 1).filter_mono nhdsWithin_le_nhds,n] with t l hl
    have r := l.point.regular.at_point
    rw [coordLine_eq,coordLine_other u (show (0 : Fin 2)≠1 by decide)] at r
    exact ⟨r,hl⟩
  obtain ⟨j0,j1,j2,j3⟩ := axial_defect (F:=F) ht a H.point.regular e b r
    (L.shift_rate ht) v c tr dv rf
  dsimp only
  refine ⟨j0,?_,?_,j3⟩
  · intro j
    rw [j1 j,H.point.metric]
    exact Finset.sum_congr rfl fun i _ => by rw [L.mixed c]
  · intro i j
    rw [j2 i j,H.time ht a r gauge,H.material_strain ph dK,H.square]
    exact path_tensor_defect ph dK H.point.spatial xK _ i j

end Ricci5.LocalMetric.ShiftedSlice
