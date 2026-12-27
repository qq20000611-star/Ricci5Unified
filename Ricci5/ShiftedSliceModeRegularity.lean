import Ricci5.ShiftedSliceBianchi

/-! The two kinds of first partials on a product parameter/fibre chart.
C² joint regularity suffices for differentiating either first partial
in either argument. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

variable {m : ℕ} {p : CoordinateSpace m}
    {f : CoordinateSpace m × CoordinateSpace d → ℝ}

theorem on_parameters
    (h : DifferentiableAt ℝ f (p,q)) :
    DifferentiableAt ℝ (fun w => f (w,q)) p :=
  (h.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜:=ℝ) p q)).differentiableAt

theorem on_fibre (h : DifferentiableAt ℝ f (p,q)) :
    DifferentiableAt ℝ (fun w => f (p,w)) q :=
  (h.hasFDerivAt.comp q (hasFDerivAt_prodMk_right (𝕜:=ℝ) p q)).differentiableAt

theorem param_d (h : ContDiffAt ℝ 2 f (p,q)) (A : Fin m) :
    DifferentiableAt ℝ (fun w : CoordinateSpace m × CoordinateSpace d =>
      D (fun v => f (v,w.2)) A w.1) (p,q) := by
  have b := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  let v : CoordinateSpace m × CoordinateSpace d := (Pi.single A 1,0)
  apply (b.clm_apply (differentiableAt_const v)).congr_of_eventuallyEq
  filter_upwards [h.eventually (by norm_num)] with w a
  have c := ((a.differentiableAt (by norm_num)).hasFDerivAt.comp w.1
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) w.1 w.2)).fderiv
  exact congrArg (fun L : CoordinateSpace m →L[ℝ] ℝ => L (Pi.single A 1)) c

theorem fibre_d (h : ContDiffAt ℝ 2 f (p,q)) (j : Fin d) :
    DifferentiableAt ℝ (fun w : CoordinateSpace m × CoordinateSpace d =>
      D (fun v => f (w.1,v)) j w.2) (p,q) := by
  have b := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  let v : CoordinateSpace m × CoordinateSpace d := (0,Pi.single j 1)
  apply (b.clm_apply (differentiableAt_const v)).congr_of_eventuallyEq
  filter_upwards [h.eventually (by norm_num)] with w a
  have c := ((a.differentiableAt (by norm_num)).hasFDerivAt.comp w.2
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) w.1 w.2)).fderiv
  exact congrArg (fun L : CoordinateSpace d →L[ℝ] ℝ => L (Pi.single j 1)) c

theorem modes_diff {M : MetricFamily d m} {V : GaugeFamily d m}
    (h : ∀ i j, ContDiffAt ℝ 2
      (fun w : CoordinateSpace m × CoordinateSpace d => M w.1 w.2 i j) (p,q))
    (a : ∀ A i, ContDiffAt ℝ 2
      (fun w : CoordinateSpace m × CoordinateSpace d => V A w.1 w.2 i) (p,q))
    (A : Fin m) (i j : Fin d) :
    DifferentiableAt ℝ (fun w : CoordinateSpace m × CoordinateSpace d =>
      modes M V A w.1 w.2 i j) (p,q) := by
  apply (param_d (h i j) A).fun_sub
  refine DifferentiableAt.fun_sum (u:=Finset.univ) ?_
  intro k _
  exact ((((a A k).differentiableAt (by norm_num)).mul (fibre_d (h i j) k)).add
    ((fibre_d (a A k) i).mul ((h k j).differentiableAt (by norm_num)))).add
    ((fibre_d (a A k) j).mul ((h i k).differentiableAt (by norm_num)))

end Ricci5.LocalMetric.ShiftedSlice
