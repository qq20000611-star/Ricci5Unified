import Ricci5.KummerA1ParallelFrame

/-! # Existence of the arclength coordinate and orthonormal parallel normals -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


structure Axes (S T R L a : ℝ) (G : MF Ix) (Z : Scalar) (A : MF N) : Prop where
  ambient : Invariant (cyl S T R) a 3 G
  arc : Arc S T R L (density G) Z
  regular : RM (cyl S T L) a 2 A
  slope : RM (cyl S T L) a 2 (MX 0 A)
  axial : AxisM (cyl S T L) A
  orth : Ortho (cyl S T L) (normalMetric G Z) A
  parallel : Parallel (cyl S T L) (generator G Z) A

theorem axes_exist (p : Fraction a) (h : 0 < R) (g : Invariant (cyl S T R) a 3 G) :
    ∃ L, 0 < L ∧ ∃ Z A, Axes S T R L a G Z A := by
  obtain ⟨b,c,Z,u⟩ := arc_exists g.toMetricData.density_reg.smooth
    g.toMetricData.density_pos h
  obtain ⟨L,l,e,m⟩ := small_ode c (g.toMetricData.generator_reg p u)
  have v := u.restrict e
  have n := g.toMetricData.normal_metric p v
  obtain ⟨Q,q,w⟩ := n.reg.orthonormal n.lower n.sym
  have d : Transport S T L a (generator G Z) Q :=
    ⟨m,g.toMetricData.generator_reg p v,v.generator_axial _,q.lower (by decide)⟩
  exact ⟨L,l,Z,frameSolve (generator G Z) Q,g,v,d.regular p,d.regX p,d.axial p,
    d.orth p (g.normal_compatible v) n.reg.smooth (v.normal_axial _) w,d.parallel p⟩

theorem Axes.shrink (d : Axes S T R L a G Z A) (t : S ≤ U) (l : r ≤ L) :
    Axes U T R r a G Z A := by
  have f := smaller (T:=T) t l
  have g := d.ambient.restrict (smaller t le_rfl)
  have v : Arc U T R r (density G) Z :=
    ⟨d.arc.base.restrict (smaller t le_rfl),d.arc.pos.restrict (smaller t le_rfl),
      fun _ e => d.arc.small _ (f e),fun _ e => d.arc.eqn _ (f e)⟩
  exact ⟨g,v,d.regular.restrict f,d.slope.restrict f,d.axial.restrict f,
    fun _ e => d.orth _ (f e),fun _ e => d.parallel (f e)⟩

theorem Axes.regZ (d : Axes S T R L a G Z A) (p : Fraction a) :
    Reg (cyl S T L) a 3 Z := d.arc.reg3 d.ambient.toMetricData.density_reg p

theorem Axes.regX (d : Axes S T R L a G Z A) (p : Fraction a) :
    Reg (cyl S T L) a 3 (X 0 Z) := d.arc.regX d.ambient.toMetricData.density_reg p

theorem Axes.posX (d : Axes S T R L a G Z A) :
    Positive (cyl S T L) (X 0 Z) := d.arc.slope d.ambient.toMetricData.density_reg.b

end Ricci5.Kummer.AxisChart
