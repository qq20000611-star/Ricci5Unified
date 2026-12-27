import Ricci5.KummerA1FrameExists

/-! # Regular metric fields and two-sided inverse identities -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H P Q A : MF ι} {D D' : Set Y} {k : ℕ} {a : ℝ} {z y : Y}


structure MetricData (D : Set Y) (a : ℝ) (k : ℕ) (G : MF ι) : Prop where
  reg : RM D a k G
  sym : Sym D G
  lower : Elliptic D G

omit [DecidableEq ι] in
theorem MetricData.restrict (g : MetricData D a k G) (e : D' ⊆ D) : MetricData D' a k G :=
  ⟨g.reg.restrict e,g.sym.restrict e,g.lower.restrict e⟩

variable [OpenD D]

theorem MetricData.inverse (g : MetricData D a k G) : RM D a k (mi G) :=
  g.reg.inv g.lower g.sym

theorem MetricData.left (g : MetricData D a k G) (e : z ∈ D) :
    (mat G z)⁻¹ * mat G z = 1 := by
  obtain ⟨A,_,v⟩ := g.reg.orthonormal g.lower g.sym
  rw [v.inv e,ortho_factor (v _ e)]

theorem MetricData.right (g : MetricData D a k G) (e : z ∈ D) :
    mat G z * (mat G z)⁻¹ = 1 := mul_eq_one_comm.mp (g.left e)

theorem MetricData.inv_sym (g : MetricData D a k G) : Sym D (mi G) := by
  obtain ⟨A,_,v⟩ := g.reg.orthonormal g.lower g.sym
  intro z e i j
  have h : ((mat G z)⁻¹)ᵀ = (mat G z)⁻¹ := by
    rw [v.inv e,Matrix.transpose_mul,Matrix.transpose_transpose]
  exact congrArg (fun m => m j i) h

theorem MetricData.inv_deriv (g : MetricData D a k G) (i : Dir) (e : z ∈ D) :
    mat (MD i (mi G)) z = -((mat G z)⁻¹ * mat (MD i G) z * (mat G z)⁻¹) := by
  have f : EqOn (mat (mm (mi G) G)) (fun _ => 1) D := fun _ x => g.left x
  have h := md_const f i e
  rw [g.inverse.smooth.deriv g.reg.smooth i e,mat_mi] at h
  have v := congrArg (fun A => A * (mat G z)⁻¹) h
  rw [add_mul,Matrix.mul_assoc _ (mat G z),g.right e,mul_one,zero_mul] at v
  exact eq_neg_of_add_eq_zero_left v

end Ricci5.Kummer.AxisChart
