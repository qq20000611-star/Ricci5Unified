import Ricci5.KummerLinkProfile

/-! A nonzero Hopf frequency yields the improved factor 1/|n| without constructing a gauge. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


theorem fibre_integral (b : Data) (m n : ℝ) (hf : Finite b m n) :
    |n| * |∫ x in polar, hel b m n x| ≤ ∫ x in polar, eng b m n x := by
  let g := fun x => b.C x * first b m n x
  let dg := fun x => b.V x * first b m n x + b.C x * X m n (b.U x) (b.V x)
  have cg : ContinuousOn g polar :=
    b.cc.mul ((continuousOn_const.mul b.cc).sub (continuousOn_const.mul b.cp))
  have eg : g π = g 0 := by
    simp [g, hf.poleX π (by simp), hf.poleX 0 (by simp)]
  have d (x) (hx : x ∈ Ioo 0 π) : HasDerivAt g (dg x) x := by
    have h : x ∈ polar := Ioo_subset_Icc_self hx
    exact (b.dc x h).mul (((b.dc x h).const_mul m).sub ((b.dp x h).const_mul n))
  have e (x) (hx : x ∈ Ioo 0 π) :
      |n * hel b m n x + dg x| ≤ eng b m n x :=
    fibre _ _ _ _ _ _ _ _ _ (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have hi := (hel_int b m n).const_mul n
  rw [← abs_mul, abs_le]
  constructor
  · have h := comparison (hf.int.add hi) cg.neg (congrArg Neg.neg eg) (by
      intro x hx
      refine ⟨_, (d x hx).neg, ?_⟩
      change -dg x ≤ eng b m n x + n * hel b m n x
      linarith only [(abs_le.mp (e x hx)).1])
    simp only [Pi.add_apply] at h; rw [integral_add hf.int hi, integral_const_mul] at h
    linarith
  · have h := comparison (hf.int.sub hi) cg eg (by
      intro x hx
      refine ⟨_, d x hx, ?_⟩
      change dg x ≤ eng b m n x - n * hel b m n x
      linarith only [(abs_le.mp (e x hx)).2])
    simp only [Pi.sub_apply] at h; rw [integral_sub hf.int hi, integral_const_mul] at h
    linarith


end Ricci5.EguchiHanson.Link.Mode
