import Ricci5.FibreCovector
import Ricci5.MetricScaling
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! B2, line 565. Under x ↦ q + r x the pullback of a covector
contributes one power of r. After the prescribed normalization the
coordinate entries have size r^ν and the equation gains two powers. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

namespace Dilation
variable (p : CoordinateSpace d) (r : ℝ)
  (m : CoordinateSpace d → CoordinateMatrix d) (b : CoordinateSpace d → CoordinateSpace d)

def coord (x : CoordinateSpace d) := p+r • x

def metric (x : CoordinateSpace d) := m (coord p r x)

def form (c : ℝ) (x : CoordinateSpace d) : CoordinateSpace d :=
  fun j => c * b (coord p r x) j

theorem partial_coord (f : CoordinateSpace d → ℝ) (i : Fin d) (x : CoordinateSpace d) :
    D (fun y => f (coord p r y)) i x = r * D f i (coord p r x) := by
  unfold coord partialDeriv
  rw [fderiv_comp_smul (f:=fun z => f (p+z)) r,fderiv_comp_add_left]
  rfl

theorem connection (x : CoordinateSpace d) (k i j : Fin d) :
    Γ (metric p r m) x k i j = r * Γ m (coord p r x) k i j := by
  unfold christoffel metric
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [partial_coord p r (fun y => m y j l),partial_coord p r (fun y => m y i l),
    partial_coord p r (fun y => m y i j)]
  ring

theorem first (c : ℝ) (x : CoordinateSpace d) (i j : Fin d) :
    gradOne (metric p r m) (form p r b c) x i j =
    c*r * gradOne m b (coord p r x) i j := by
  unfold gradOne connOne form
  rw [partial_scale,partial_coord p r (fun y => b y j),mul_sub,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    rw [connection]
    ring

theorem second (c : ℝ) (x : CoordinateSpace d) (i j k : Fin d) :
    nablaTensor (metric p r m) (gradOne (metric p r m) (form p r b c)) x i j k =
      c*r^2 * nablaTensor m (gradOne m b) (coord p r x) i j k := by
  simp only [nablaTensor,first,connection,partial_scale,mul_sub,Finset.mul_sum]
  rw [partial_coord p r (fun y => gradOne m b y j k)]
  congr 1
  · congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem rough (c : ℝ) (x : CoordinateSpace d) (j : Fin d) :
    roughOne (metric p r m) (form p r b c) x j =
      c*r^2 * roughOne m b (coord p r x) j := by
  simp only [roughOne,second,Finset.mul_sum]
  unfold metric
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem normalized {r : ℝ} (hr : 0<r) (ν : ℝ) (x : CoordinateSpace d) (j : Fin d) :
    form p r b (r^ν) x j = r^(ν-1) * (r*b (coord p r x) j) ∧
    roughOne (metric p r m) (form p r b (r^ν)) x j =
      r^(ν+2) * roughOne m b (coord p r x) j := by
  constructor
  · rw [form,← mul_assoc,← Real.rpow_add_one hr.ne',sub_add_cancel]
  · rw [rough,Real.rpow_add hr,Real.rpow_two]

end Dilation

end Ricci5.LocalMetric.ShiftedSlice
