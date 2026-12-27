import Ricci5.FibreBianchiLie
import Ricci5.ShiftedSliceFamilyDefect

/-! Insert the prescribed rough Laplace equation of B2 into the
actual axial calculation. The vector V is lowered with the fibre metric. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

variable {m : ℕ} {M : MetricFamily d m} {V : GaugeFamily d m}
  {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}

def variation (M : MetricFamily d m) (A : Fin m) (p : CoordinateSpace m)
    (q : CoordinateSpace d) : CoordinateMatrix d :=
  fun i j => D (fun y => M y q i j) A p

def GaugeEquation (M : MetricFamily d m) (V : GaugeFamily d m)
    (p : CoordinateSpace m) (q : CoordinateSpace d) : Prop :=
  ∀ A j, roughOne (M p) (lowerField (M p) (V A p)) q j =
    bianchi (M p) (variation M A p) q j

theorem FamilyRegular.fibre (h : FamilyRegular M V P u q) : RegularAt (M (P u)) q := by
  have a : ContDiffAt ℝ 2 (fun y => (P u,y)) q := contDiffAt_const.prodMk contDiffAt_id
  exact ⟨a.continuousAt.eventually h.positive,
    fun i j => (h.metric i j).comp (f:=fun y => (P u,y)) q a⟩

theorem FamilyRegular.correction (h : FamilyRegular M V P u q) (A : Fin m) (k : Fin d) :
    ContDiffAt ℝ 2 (fun y => V A (P u) y k) q :=
  (h.fields A k).comp (f:=fun y => (P u,y)) q (contDiffAt_const.prodMk contDiffAt_id)

theorem FamilyRegular.variation (h : FamilyRegular M V P u q) (A : Fin m) (i j : Fin d) :
    DifferentiableAt ℝ (fun y => ShiftedSlice.variation M A (P u) y i j) q :=
  on_fibre (param_d (h.metric i j) A)

theorem FamilyRegular.bianchi_zero (h : FamilyRegular M V P u q)
    (b : GaugeEquation M V (P u) q)
    (rf : ∀ i j, OrthogonalSlice.fibreRicci (M (P u)) q i j=0) (A : Fin m) (j : Fin d) :
    bianchi (M (P u)) (modes M V A (P u)) q j=0 :=
  gauge_corrected h.fibre (h.correction A) (h.variation A) rf (b A) j

theorem gauged_family_defect {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
    {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2} {q : CoordinateSpace 4}
    (h : FamilyRegular M V P u q)
    (tr : TraceFreeNear M V (P u) q)
    (b : GaugeEquation M V (P u) q)
    (rf : ∀ i j, OrthogonalSlice.fibreRicci (M (P u)) q i j=0) :
    let x := insertSlice (u 0) q
    let G := axialMetric M V P (u 1)
    let E := defect G (physicalRate M V P u q) (axialGauge V P (u 1)) x
    let K := modes M V
    (∑ j, against (G x) E j * normal (G x) j) = -sizeSq G x/2 ∧
    (∀ j : Fin 4, against (G x) E j.succ =
      ∑ i, M (P u) q i j * mixedFirst V P u q i) ∧
    (∀ i j : Fin 4, E i.succ j.succ =
      (∑ A, K A (P u) q i j * heat P u A) +
        axialQuadratic V K P u q (M (P u) q)⁻¹ i j) ∧
    scalar G x= -sizeSq G x/4 := by
  exact family_defect h tr (h.bianchi_zero b rf) rf

end Ricci5.LocalMetric.ShiftedSlice
