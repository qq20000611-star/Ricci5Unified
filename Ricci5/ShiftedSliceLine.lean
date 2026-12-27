import Ricci5.ShiftedSlicePath

/-! Ordinary time and axial derivatives along the parameter plane,
with the same coordinate conventions as insertSlice. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

def coordLine {n : ℕ} (v : CoordinateSpace n) (i : Fin n) (r : ℝ) :=
  v + (r-v i) • (Pi.single i 1 : CoordinateSpace n)

theorem line_derivative {n : ℕ} {v : CoordinateSpace n} {f : CoordinateSpace n → ℝ}
    (h : DifferentiableAt ℝ f v) (i : Fin n) :
    HasDerivAt (fun r => f (coordLine v i r)) (D f i v) (v i) := by
  have a : HasDerivAt (coordLine v i) (Pi.single i 1) (v i) := by
    simpa only [id_eq,one_smul] using!
      ((((hasDerivAt_id (v i)).sub_const (v i)).smul_const (Pi.single i (1:ℝ) :
        CoordinateSpace n)).const_add v)
  have b : coordLine v i (v i)=v := by simp [coordLine]
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq _ a b.symm

theorem axial_line (z r : ℝ) (q : CoordinateSpace d) :
    coordLine (insertSlice z q) 0 r = insertSlice r q := by
  funext i
  cases i using Fin.cases with
  | zero => simp [coordLine,insertSlice]
  | succ i => simp [coordLine,insertSlice]

theorem axial_derivative {z : ℝ} {f : CoordinateSpace (d+1) → ℝ}
    (h : DifferentiableAt ℝ f (insertSlice z q)) :
    HasDerivAt (fun r => f (insertSlice r q)) (D f 0 (insertSlice z q)) z := by
  have a := line_derivative h 0
  simp_rw [axial_line] at a
  exact a

theorem compare_axial {f : CoordinateSpace (d+1) → ℝ} {w : CoordinateSpace 2 → ℝ}
    (hf : DifferentiableAt ℝ f (insertSlice (u 0) q))
    (hw : DifferentiableAt ℝ w u)
    (e : ∀ᶠ r in 𝓝 (u 0), f (insertSlice r q)=w (coordLine u 0 r)) :
    D f 0 (insertSlice (u 0) q)=D w 0 u :=
  (axial_derivative hf).unique ((line_derivative hw 0).congr_of_eventuallyEq e)

theorem lift_diff {V : GaugeFamily d m}
    (h : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (k : Fin d) (r : ∀ A, DifferentiableAt ℝ (fun p => V A p q k) (P u)) (a : Fin 2) :
    DifferentiableAt ℝ (fun y => pathLift V P y a q k) u :=
  DifferentiableAt.fun_sum (u:=Finset.univ) fun A _ =>
    ((r A).comp u (path_diff h)).mul (speed_diff h a A)

end Ricci5.LocalMetric.ShiftedSlice
