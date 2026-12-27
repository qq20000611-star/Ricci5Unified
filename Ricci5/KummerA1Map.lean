import Ricci5.KummerA1Coordinates

/-! # Time-preserving spatial substitutions and their componentwise chain rule -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

abbrev Position := Y → E
def lift (φ : Position) (z : Y) := (z.1,φ z)
def part (φ : Position) (i : Ix) : Scalar := fun z => φ z i
def smoothMap (D : Set Y) (φ : Position) := ∀ z ∈ D, ContDiffAt ℝ ∞ φ z

variable {φ : Position} {D D' : Set Y} {F : Scalar} {z : Y}

theorem expand (x : E) : (∑ i : Ix, x i • e i) = x := move_full _
theorem smoothMap_of_parts (f : ∀ i, Smooth D (part φ i)) : smoothMap D φ := by
  intro z h
  have g : (fun y => ∑ i, φ y i • e i) = φ := funext fun y => expand _
  rw [←g]
  exact ContDiffAt.sum fun i _ => (f i z h).smul contDiffAt_const

theorem smoothMap.part (g : smoothMap D φ) (i : Ix) : Smooth D (AxisChart.part φ i) :=
  fun z h => (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contDiffAt.comp z (g z h)

theorem smoothMap.lift (g : smoothMap D φ) {z : Y} (e : z ∈ D) :
    ContDiffAt ℝ ∞ (AxisChart.lift φ) z :=
  contDiffAt_fst.prodMk (g _ e)

theorem Smooth.compose (f : Smooth D' F) (g : smoothMap D φ) (v : MapsTo (lift φ) D D') :
    Smooth D (F ∘ lift φ) :=
  fun z e => (f _ (v e)).comp z (g.lift e)

theorem smoothMap.line (g : smoothMap D φ) (p : z ∈ D) (j : Dir) :
    HasDerivAt (fun t => AxisChart.lift φ (AxisHeat.line z (dir j) t))
      (clockUnit j,∑ i, pd j (AxisChart.part φ i) z • e i) 0 := by
  have u : HasDerivAt (fun t => (AxisHeat.line z (dir j) t).1) (clockUnit j) 0 := by
    simp only [time_line_eq]
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const (clockUnit j)).const_add z.1
  have a := HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun i t => AxisChart.part φ i (AxisHeat.line z (dir j) t) • e i)
    (fun i _ => ((g.part i).along j p).smul_const (e i))
  simp only [AxisChart.part,expand] at a
  exact u.prodMk a

end Ricci5.Kummer.AxisChart
