import Ricci5.KummerA1ReflectionConnection
import Ricci5.KummerA1ODESpatial

/-! # The transverse block and its uniformly elliptic axis trace -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


def normalBlock (G : MF Ix) : MF N := fun i j => G i.succ j.succ
def extendVec (v : N → ℝ) : Ix → ℝ := Fin.cons 0 v
def normalMetric (G : MF Ix) (Z : Scalar) : MF N :=
  fun i j => atZ Z (normalBlock G i j)
def density (G : MF Ix) := root (G 0 0)

theorem extend_form (G : MF Ix) (z : Y) (v w : N → ℝ) :
    form (mat G z) (extendVec v) (extendVec w) = form (mat (normalBlock G) z) v w := by
  simp [form_eq,extendVec,normalBlock,Ix,Fin.sum_univ_succ,N]

theorem normal_lower (m : ℝ) (g : lowerBound (mat G z) m) :
    lowerBound (mat (normalBlock G) z) m := by
  intro v
  have p := g (extendVec v)
  rw [extend_form] at p
  have h : ∑ i, (extendVec v i)^2 = ∑ j, (v j)^2 := by
    rw [Fin.sum_univ_succ]; simp [extendVec]
  rwa [h] at p

theorem MetricData.block (g : MetricData D a k G) : MetricData D a k (normalBlock G) := by
  obtain ⟨m,d,h⟩ := g.lower
  exact ⟨fun _ _ => g.reg _ _,fun _ j _ _ => g.sym _ j _ _,
    m,d,fun _ j => normal_lower _ (h _ j)⟩

theorem MetricData.density_reg [OpenD D] (g : MetricData D a k G) :
    Reg D a k (density G) := (g.reg 0 0).sqrt (g.lower.diag _)
theorem MetricData.density_pos (g : MetricData D a k G) :
    Positive D (density G) := (g.lower.diag 0).sqrt

theorem MetricData.normal_metric (g : MetricData (cyl S T R) a 3 G) (p : Fraction a)
    (v : Arc S T R L (density G) Z) : MetricData (cyl S T L) a 3 (normalMetric G Z) := by
  obtain ⟨m,d,b⟩ := g.block.lower
  exact ⟨fun i j => (g.block.reg i j).compThree p (v.subst g.density_reg p),
    fun _ e => g.block.sym _ (v.maps e),m,d,fun _ e => b _ (v.maps e)⟩

end Ricci5.Kummer.AxisChart
