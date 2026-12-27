import Ricci5.KummerB4Shape

/-! # Quantitative mixed scale control of the reduced shear -/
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
def columns (z : Shift X) (t : ℝ) : Shift X :=
  (z.β,z.d.comp (stretch t),slot2 x y => z.dd (stretch t x) (stretch t y))

theorem columns_smooth : ContDiff ℝ 2 (fun x : Shift X × ℝ => columns x.1 x.2) := by
  unfold columns
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · fun_prop
  · fun_prop
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle2_apply]; fun_prop

theorem columns_zero (t : ℝ) : columns (0 : Shift X) t = 0 := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply ContinuousLinearMap.ext; intro x; rfl
  · apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y; rfl

theorem columns_slow (b : Shift X) (t : ℝ) : t • columns b t = b.slow t := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y; rfl

theorem Bounds.shifted (h : z.Bounds d m) (p : Small l) : H d (l*m) (z.shifted l) := by
  have n := (Nearby.toZero h.shear h.decay).pair (Nearby.refl (p.fixed d) h.nonneg)
  have c : H d m (fun i => columns (z.b i) (l i.1)) :=
    (n.map columns_smooth).dist.congr fun i => by simp only [columns_zero,sub_zero,fixed]
  exact (c.atScale p.nonneg).congr fun _ => columns_slow _ _

end SliceData

end Ricci5.Kummer.Residual
