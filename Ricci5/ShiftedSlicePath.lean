import Ricci5.ShiftedSliceBracket

/-! Two-parameter paths. The zeroth coordinate is z and the first
coordinate is physical time. The label A ranges over all parameters. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

abbrev GaugeFamily (d m : ℕ) :=
  Fin m → CoordinateSpace m → CoordinateSpace d → CoordinateSpace d
variable {V : GaugeFamily d m}

def speed (P : CoordinateSpace 2 → CoordinateSpace m) (u : CoordinateSpace 2)
    (a : Fin 2) (A : Fin m) := D (fun y => P y A) a u

def pathLift (V : GaugeFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (a : Fin 2) (q : CoordinateSpace d) (k : Fin d) :=
  ∑ A, V A (P u) q k * speed P u a A

theorem path_diff (h : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u) :
    DifferentiableAt ℝ P u :=
  differentiableAt_pi.mpr fun A => (h A).differentiableAt (by norm_num)

theorem speed_diff (h : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u) (a : Fin 2) (A : Fin m) :
    DifferentiableAt ℝ (fun y => speed P y a A) u :=
  (((h A).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    (by norm_num)

theorem path_comp {f : CoordinateSpace m → ℝ}
    (hf : DifferentiableAt ℝ f (P u)) (h : DifferentiableAt ℝ P u) (a : Fin 2) :
    D (fun y => f (P y)) a u=∑ B, speed P u a B * D f B (P u) := by
  let v := fderiv ℝ P u (Pi.single a 1)
  have he (B) : speed P u a B = v B := by
    have ha := (hasFDerivAt_apply (𝕜:=ℝ) B (P u)).comp u h.hasFDerivAt
    exact congrArg (fun L : CoordinateSpace 2 →L[ℝ] ℝ => L (Pi.single a 1)) ha.fderiv
  have hv : v=∑ B, v B • (Pi.single B 1 : CoordinateSpace m) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ (f ∘ P) u _ = _
  rw [(hf.hasFDerivAt.comp u h.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (P u) v=_
  conv_lhs => rw [hv,map_sum]
  simp only [map_smul,smul_eq_mul,partialDeriv,he]

theorem lift_derivative (h : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (k : Fin d) (r : ∀ A, DifferentiableAt ℝ (fun p => V A p q k) (P u)) (a b : Fin 2) :
    D (fun y => pathLift V P y a q k) b u =
      ∑ A, ((∑ B, speed P u b B * D (fun p => V A p q k) B (P u)) * speed P u a A +
        V A (P u) q k * D (fun y => speed P y a A) b u) := by
  have c (A) : DifferentiableAt ℝ (fun y => V A (P y) q k) u :=
    (r A).comp u (path_diff h)
  unfold pathLift
  rw [partial_sum_at (f:=fun A y => V A (P y) q k * speed P y a A)
    (fun A => (c A).mul (speed_diff h a A))]
  apply Finset.sum_congr rfl
  intro A _
  rw [partial_mul_at (c A) (speed_diff h a A),path_comp (r A) (path_diff h)]

theorem mixed_cancel (h : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (k : Fin d) (r : ∀ A, DifferentiableAt ℝ (fun p => V A p q k) (P u)) :
    D (fun y => pathLift V P y 0 q k) 1 u - D (fun y => pathLift V P y 1 q k) 0 u =
      ∑ A, ∑ B, D (fun p => V A p q k) B (P u) *
        (speed P u 1 B * speed P u 0 A - speed P u 0 B * speed P u 1 A) := by
  rw [lift_derivative h k r,lift_derivative h k r,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A _
  have s : D (fun y => speed P y 0 A) 1 u=D (fun y => speed P y 1 A) 0 u :=
    partials_commute (h A) 1 0
  rw [s,add_sub_add_right_eq_sub,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun B _ => by ring

end Ricci5.LocalMetric.ShiftedSlice
