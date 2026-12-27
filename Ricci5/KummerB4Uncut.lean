import Ricci5.KummerB4ReferenceForm

/-! # All unspliced components at the two geometric weights -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace SliceData
variable {z : SliceData I X}
variable {a : Frame X ι} {u v kt : Points I → ℝ} {e : I → ℝ}
def uncut (z : SliceData I X) (a : Frame X ι) (l : I → ℝ) (kt u v : Points I → ℝ)
    (i : Points I) :=
  (z.shifted l i).remainder a (z.k i) (z.r i) (z.stretched l i) (kt i) (z.timeD l i)
    (z.twist l i) (z.motion l i) (z.motionD l i) (u i) (v i)

structure Exact (z : SliceData I X) (a : Frame X ι) (l : I → ℝ) : Prop where
  slice : ∀ i, (z.shifted l i).Exact a (z.k i) (z.r i) (z.stretched l i)
  sym : ∀ i x y, z.timeD l i x y = z.timeD l i y x

theorem Exact.uncut_bound (g : z.Exact a l) (h : z.Bounds d m) (p : Small l)
    (hu : H d e u) (hv : H d e v) (kt : Points I → ℝ) (x y : Space X) :
    H d (l^2*m + e*(l*m)) (fun i => z.uncut a l kt u v i x y) := by
  apply from_blocks (F:=z.uncut a l kt u v)
  · exact fun i => Shift.remainder_sym _ _ _ _ _ _ _ _ _ _ _ _ (g.slice i) (g.sym i)
  · have q := (h.lapse.mul_left (h.trace p.nonneg a)).times (-(2:ℝ)⁻¹)
    refine (q.mono (u:=l^2*m+e*(l*m)) (fun i => le_add_of_nonneg_right
      (mul_nonneg (hu.nonneg i) ((p.mul h.small).nonneg i)))).congr ?_
    intro i
    rw [uncut,Shift.remainder_apply,(g.slice i).normal_block,q_axis]
    ring
  · intro z₁
    refine (h.mixed p hu hv z₁).congr fun i => ?_
    rw [uncut,Shift.remainder_apply,(g.slice i).mixed,q_up,mul_zero,sub_zero]
  · intro z₁ z₂
    refine (h.axial p.nonneg hu z₁ z₂).congr fun i => ?_
    rw [uncut,Shift.remainder_apply,(g.slice i).HH,q_up,mul_zero,zero_mul,sub_zero]

end SliceData

end Ricci5.Kummer.Residual
