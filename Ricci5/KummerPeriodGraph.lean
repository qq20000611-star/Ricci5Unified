import Ricci5.CapTestBasis

/-! The marked Kummer graph in a real intersection space. The inputs
are the pairings of the three flat classes and the sixteen exceptional
classes. No choice of coordinates outside their span is required. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Ricci5.PeriodMoments.KummerGraph
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

structure Marking (B : Type*) [AddCommGroup B] [Module ℝ B] where
  Q : B →ₗ[ℝ] B →ₗ[ℝ] ℝ
  symm : ∀ x y, Q x y=Q y x
  e : Fin 3 → B
  k : Fin 16 → B
  flat : ∀ i j, Q (e i) (e j)=if i=j then 1 else 0
  orth : ∀ i j, Q (e i) (k j)=0
  tips : ∀ i j, Q (k i) (k j)=if i=j then -1/2 else 0

def delta (u : Coeff) := 1-8*(u ⬝ᵥ u)
def gram (u : Coeff) : PeriodMatrix := 1 + (-8:ℝ) • vecMulVec u u

namespace Marking
variable (m : Marking B)

def total := ∑ i, m.k i
def plane (u : Coeff) (i : Fin 3) := m.e i+u i • m.total
def base (u : Coeff) := ∑ i, u i • m.e i
def orthogonal (u : Coeff) := m.total+(8:ℝ) • m.base u

theorem flat_total (i) : m.Q (m.e i) m.total=0 := by simp [total,map_sum,m.orth]
theorem total_flat (i) : m.Q m.total (m.e i)=0 := (m.symm _ _).trans (m.flat_total i)

theorem tip_total (i) : m.Q (m.k i) m.total = -1/2 := by
  simp [total,map_sum,m.tips]

theorem total_total : m.Q m.total m.total= -8 := by
  have h : m.Q m.total m.total=∑ i,m.Q (m.k i) m.total := by
    rw [show m.Q m.total=∑ i,m.Q (m.k i) from map_sum _ _ _,LinearMap.sum_apply]
  rw [h]
  simp only [m.tip_total]
  norm_num

theorem period (u : Coeff) (c : ℝ) (i) :
    m.Q (c • m.total) (m.plane u i)= -8*c*u i := by
  simp only [plane,map_smul,map_add,LinearMap.smul_apply,smul_eq_mul,m.total_flat,m.total_total]
  ring

theorem plane_gram (u : Coeff) (i j) : m.Q (m.plane u i) (m.plane u j)=gram u i j := by
  simp only [plane,map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    m.total_flat,m.flat_total,m.total_total,m.flat,gram,Matrix.add_apply,
    Matrix.one_apply,Matrix.smul_apply,vecMulVec_apply]
  ring

theorem base_plane (u : Coeff) (i) : m.Q (m.base u) (m.plane u i)=u i := by
  rw [m.symm]
  simp [base,plane,map_sum,m.flat,m.total_flat,LinearMap.add_apply,LinearMap.smul_apply]

theorem orthogonal_plane (u : Coeff) (i) : m.Q (m.orthogonal u) (m.plane u i)=0 := by
  have p := m.period u 1 i
  rw [one_smul] at p
  rw [orthogonal,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,p,m.base_plane]
  simp only [smul_eq_mul]
  ring

theorem period_test (u : Coeff) (c : ℝ) :
    c • m.total - ∑ j, (m.Q (c • m.total) (m.plane u j)) • m.e j =
      c • m.orthogonal u := by
  simp only [m.period,orthogonal,base,smul_add,Finset.smul_sum,Fin.sum_univ_three]
  module

theorem normalized_period {V : ℝ} (hv : 0<V) (Ξ : Coeff) (i) :
    m.Q ((-2*Real.sqrt (2*V)/16) • m.total)
      (m.plane (fun j => Ξ j/Real.sqrt (2*V)) i)=Ξ i := by
  rw [m.period]
  field_simp
  <;> ring

end Marking

end Ricci5.PeriodMoments.KummerGraph
