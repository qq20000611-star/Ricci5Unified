import Ricci5.KummerA1GaugeFailure

/-! # A fixed anchored arclength coordinate and the identity normal frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

def standard : MF N := matrixField fun _ => 1

@[simp] theorem standard_mat (z : Y) : mat standard z = 1 := rfl

theorem standard_smooth (D : Set Y) : SM D standard := fun _ _ => Smooth.const D _

theorem straight (F : Scalar) : Arc (-1) 0 1 1 (density (shear F)) (sp 0) := by
  rw [shear_density]
  refine ⟨Smooth.const _ _,⟨1,zero_lt_one,fun _ _ => le_rfl⟩,fun _ e => sp_lt e 0,?_⟩
  intro z e
  simp [prim_eq,sp,pin,axisPt,AxisHeat.e]

theorem slope_axes (g : Invariant unitCyl a 3 (slopeMetric a ε)) :
    Axes (-1) 0 1 1 a (slopeMetric a ε) (sp 0) standard := by
  refine ⟨g,straight _,fun _ _ => Reg.const _ _ _ _,?_,fun _ _ _ _ => rfl,?_,?_⟩
  · intro i j
    change Reg unitCyl a 2 (pd (some 0) (fun _ => (1:Matrix N N ℝ) i j))
    rw [pd_constant]
    exact Reg.const _ _ _ _
  · intro z _
    rw [slopeMetric,shear_normal,standard_mat]
    simp
  intro z e
  rw [MX,md_const (G:=standard) (m:=1) (fun _ _ => rfl) _ e,mat_mm,
    slope_generator _ (in_past e),Matrix.zero_mul]

theorem fixed_chart (p : Fraction a) (s : -1 < S) (g : Invariant unitCyl a 3 (slopeMetric a ε)) :
    ∃ L, 0 < L ∧ ∃ φ, RegularChart S 0 1 L a (slopeMetric a ε) (sp 0) standard φ := by
  obtain ⟨b,c,m,l,_⟩ := room_exists s zero_lt_one
  have u := slope_axes g
  have h : Seed S 0 1 b a (slopeMetric a ε) (sp 0) standard
      (construct (slopeMetric a ε) (sp 0) standard) :=
    ⟨u.shrink s.le l,u.adapted p m⟩
  obtain ⟨d,r,_,v⟩ := h.chart zero_lt_one c
  obtain ⟨L,w,k,j⟩ := v.elliptic p r
  exact ⟨L,w,_,v.restrict k,j⟩

end Sharp

end Ricci5.Kummer.AxisChart
