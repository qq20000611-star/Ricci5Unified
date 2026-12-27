import Ricci5.KummerA1FrameStep

/-! # Existence of a uniformly regular orthonormal frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H P Q A : MF ι} {D D' : Set Y} {k : ℕ} {a : ℝ} {z y : Y}


def Ortho (D : Set Y) (G A : MF ι) :=
  ∀ z ∈ D, (mat A z)ᵀ * mat G z * mat A z = 1

theorem partial_exists [OpenD D] (g : RM D a k G) (b : Elliptic D G) (y : Sym D G)
    (s : Finset ι) : ∃ A, PartialFrame D a k G A s := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ _ => 0,fun _ _ => Reg.const _ _ _ 0,by simp,by simp⟩
  | @insert i s h ih =>
    obtain ⟨A,v⟩ := ih
    exact ⟨_,v.step g b y h⟩

theorem RM.orthonormal [OpenD D] (g : RM D a k G) (b : Elliptic D G)
    (y : Sym D G) : ∃ A, RM D a k A ∧ Ortho D G A := by
  obtain ⟨A,p⟩ := partial_exists g b y Finset.univ
  refine ⟨A,p.reg,fun z e => Matrix.ext fun i j => ?_⟩
  rw [form_columns,Matrix.one_apply]
  exact p.orth z e i (Finset.mem_univ _) j (Finset.mem_univ _)

theorem ortho_inv {A g : Matrix ι ι ℝ} (e : Aᵀ * g * A = 1) :
    A⁻¹ = Aᵀ * g := Matrix.inv_eq_left_inv e

theorem ortho_factor {A g : Matrix ι ι ℝ} (e : Aᵀ * g * A = 1) :
    A * Aᵀ * g = 1 := by rw [Matrix.mul_assoc]; exact mul_eq_one_comm.mp e

theorem Ortho.inv (h : Ortho D G A) (e : z ∈ D) :
    (mat G z)⁻¹ = mat A z * (mat A z)ᵀ := Matrix.inv_eq_left_inv (ortho_factor (h _ e))

theorem RM.inv [OpenD D] (g : RM D a k G) (b : Elliptic D G)
    (y : Sym D G) : RM D a k (mi G) := by
  obtain ⟨A,h,f⟩ := g.orthonormal b y
  exact (h.mul h.tr).congr (fun _ e => (f.inv e).symm)

end Ricci5.Kummer.AxisChart
