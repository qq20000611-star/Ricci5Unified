import Ricci5.KummerA1ReflectionMetric

/-! # Parity of the connection and total geodesicity of the fixed axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {G H P Q A : MF Ix} {D D' : Set Y} {k : ℕ} {a S T R : ℝ}
  {z y : Y} {i j l m : Ix} {F U : Scalar} {b c : ℝ}


theorem Isometric.first_kind (v : Isometric (cyl S T R) G) (g : SM (cyl S T R) G)
    (l i j : Ix) :
    HasParity (cyl S T R) (reflectSign l * reflectSign i * reflectSign j)
      (firstKind G i l j) := by
  intro z e
  simp only [firstKind,(v l j).dx (g l j) i z e,(v l i).dx (g l i) j z e,
    (v i j).dx (g i j) l z e]
  ring

theorem Isometric.connection (v : Isometric (cyl S T R) G)
    (g : MetricData (cyl S T R) a k G) (l i j : Ix) :
    HasParity (cyl S T R) (reflectSign l * reflectSign i * reflectSign j) (gamma G l i j) := by
  intro z e
  rw [gamma_eq,gamma_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [v.inv g l m z e,v.first_kind g.reg.smooth m i j z e]
  linear_combination reflectSign l * reflectSign i * reflectSign j *
    mi G l m z * firstKind G i m j z * reflectSign_sq m

structure Invariant (D : Set Y) (a : ℝ) (k : ℕ) (G : MF Ix) : Prop
    extends MetricData D a k G where
  iso : Isometric D G

theorem Invariant.restrict (g : Invariant D a k G) (p : D' ⊆ D) : Invariant D' a k G :=
  ⟨g.toMetricData.restrict p,g.iso.restrict p⟩

theorem Invariant.vanish (g : Invariant (cyl S T R) a k G)
    (h : reflectSign l * reflectSign i * reflectSign j = -1) (e : z ∈ cyl S T R) :
    gamma G l i j (axis z) = 0 := by
  have v := g.iso.connection g.toMetricData l i j
  rw [h] at v
  exact v.zero e

theorem Invariant.zz (g : Invariant (cyl S T R) a k G)
    (n : l ≠ 0) (e : z ∈ cyl S T R) : gamma G l 0 0 (axis z) = 0 :=
  g.vanish (by simp [sign_ne_zero n]) e
theorem Invariant.zt (g : Invariant (cyl S T R) a k G)
    (n : i ≠ 0) (e : z ∈ cyl S T R) : gamma G 0 0 i (axis z) = 0 :=
  g.vanish (by simp [sign_ne_zero n]) e
theorem Invariant.normal (g : Invariant (cyl S T R) a k G)
    (n : l ≠ 0) (b : i ≠ 0) (c : j ≠ 0) (e : z ∈ cyl S T R) :
    gamma G l i j (axis z) = 0 :=
  g.vanish (by simp [sign_ne_zero n,sign_ne_zero b,sign_ne_zero c]) e

end Ricci5.Kummer.AxisChart
