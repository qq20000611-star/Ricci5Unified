import Ricci5.KummerUnitMixed

/-! The three defect components without the TT and Ricci flatness assumptions. These identities apply before solving the nonlinear problem. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
open OrthogonalSlice (fibreRicci lieMetric tangential)
set_option maxHeartbeats 2500000

variable {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
    {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2} {q : CoordinateSpace 4}

theorem FamilyRegular.gauged_row (h : FamilyRegular M V P u q) :
    let x := insertSlice (u 0) q
    let G := axialMetric M V P (u 1)
    ∀ j, against (G x) (gaugedTime G (physicalRate M V P u q) (axialGauge V P (u 1)) x) j =
      ∑ i : Fin 4, G x i.succ j * mixedFirst V P u q i := by
  let F := axialMetric M V P
  have H := h.marked
  have g : tangential (axialGauge V P (u 1)) (u 0) =ᶠ[𝓝 q] pathLift V P u 1 := Filter.EventuallyEq.of_eq
    (in_fibre V P u)
  have L := H.lift_data (s:=Set.univ) (χ:=axialGauge V P (u 1))
    (fun A => (h.phase A).of_le (by norm_num)) h.gauge g
    (Eventually.of_forall (in_axis V P u q))
  have b : ∀ᶠ t in 𝓝[Set.univ] (u 1), (F t (insertSlice (u 0) q)).PosDef ∧
      depth (F t) (insertSlice (u 0) q)=1 := by
    filter_upwards [(H.along 1).filter_mono nhdsWithin_le_nhds,
      h.time_depth.filter_mono nhdsWithin_le_nhds] with t l hl
    have r := l.point.regular.at_point
    rw [coordLine_eq,coordLine_other u (show (0 : Fin 2)≠1 by decide)] at r
    exact ⟨r,hl⟩
  have d := time_against (G:=fun w => F w (insertSlice (u 0) q))
    (dt:=physicalRate M V P u q) (b:=betaRate V P u q)
    (Set.mem_univ _) uniqueDiffWithinAt_univ b (h.rate Set.univ) (L.shift_rate (Set.mem_univ _))
  intro x G j
  have v : ∀ᶠ y in 𝓝 x, axialGauge V P (u 1) y 0=0 := Eventually.of_forall fun _ => rfl
  rw [gauged_against (b:=betaRate V P u q) h.ambient.1 h.ambient.2 v h.chi d]
  exact Finset.sum_congr rfl fun i _ => by rw [L.mixed h.chi]

theorem FamilyRegular.unit_defect (h : FamilyRegular M V P u q) :
    let x := insertSlice (u 0) q
    let G := axialMetric M V P (u 1)
    let E := defect G (physicalRate M V P u q) (axialGauge V P (u 1)) x
    let K := modes M V
    let T := pathTensor K P u 0
    (∑ j, against (G x) E j * normal (G x) j) =
      -advance G (fun y => trace (raised G y)) x - sizeSq G x/2 ∧
    (∀ j : Fin 4, against (G x) E j.succ =
      (∑ i, M (P u) q i j * mixedFirst V P u q i) + bianchi (M (P u)) T q j -
        partialDeriv (fibreTrace (M (P u)) T) j q / 2) ∧
    (∀ i j : Fin 4, E i.succ j.succ =
      (∑ A, K A (P u) q i j * heat P u A) + axialQuadratic V K P u q (M (P u) q)⁻¹ i j +
      2*fibreRicci (M (P u)) q i j - trace (raised G x)/2*T q i j) := by
  intro x G E K T
  have H := h.marked
  have r := h.ambient.1
  have e := h.ambient.2
  have a := h.gauged_row
  dsimp only at a
  refine ⟨?_,?_,?_⟩
  · unfold E
    dsimp only [G,x]
    simp only [defect_normalRow,add_mul,Finset.sum_add_distrib,
      vertical_against_twice r.at_point a,mul_assoc,← Finset.mul_sum]
    change 0+2*normalNormal G x=_
    rw [unit_normal r e]
    ring
  · intro j
    unfold E
    rw [defect_normalRow,a,h.unit_mixed,← add_sub_assoc]
    have md (i : Fin 4) : G x i.succ j.succ = M (P u) q i j :=
      congrArg (fun A : CoordinateMatrix 4 => A i j) H.point.metric
    have eq : (∑ i : Fin 4, G x i.succ j.succ * mixedFirst V P u q i) =
        ∑ i, M (P u) q i j * mixedFirst V P u q i :=
      Finset.sum_congr rfl fun i _ => congrArg (· * mixedFirst V P u q i) (md i)
    exact congrArg (fun v => v + bianchi (M (P u)) T q j -
      partialDeriv (fibreTrace (M (P u)) T) j q / 2) eq
  · intro i j
    have c : ∀ᶠ y in 𝓝 x, axialGauge V P (u 1) y 0=0 := Eventually.of_forall fun _ => rfl
    have g : tangential (axialGauge V P (u 1)) (u 0) =ᶠ[𝓝 q] pathLift V P u 1 :=
      Filter.EventuallyEq.of_eq (in_fibre V P u)
    have ph : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u := fun A => (h.phase A).of_le (by norm_num)
    have t := H.time (dt:=physicalRate M V P u q) (χ:=axialGauge V P (u 1))
      (Set.mem_univ _) uniqueDiffWithinAt_univ (h.rate Set.univ) g i j
    unfold E
    rw [defect,gaugedTime,lie_horizontal (V:=axialGauge V P (u 1)) r h.chi,
      projected_vertical c,c.self_of_nhds,unit_horizontal r e,H.ricci,H.material_strain ph h.param_modes,
      H.square,H.strain]
    rw [← path_tensor_defect ph h.param_modes H.point.spatial h.spatial_modes _ i j,← t]
    ring

end Ricci5.LocalMetric.ShiftedSlice
