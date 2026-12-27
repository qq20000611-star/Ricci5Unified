import Ricci5.KummerB3Translation

/-! # Drift data on the open time interval and the anchored difference -/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection

theorem mv_abs {g g' : ℝ → ℝ} {M : ℝ}
    (h : ∀ x, HasDerivAt g (g' x) x) (k : ∀ x, |g' x| ≤ M) (x y : ℝ) :
    |g x-g y| ≤ M*|x-y| := by
  simp_rw [← Real.norm_eq_abs] at k ⊢
  exact (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (h z).hasDerivWithinAt) (fun z _ => k z) (mem_univ y) (mem_univ x)

structure Drift (U T α M : ℝ) (d : Axial → ℝ) where
  dz : Axial → ℝ
  time : U < T
  exponent : α ∈ Ioo (0:ℝ) 1
  pos : 0 < M
  continuous : ContinuousOn d {x | x.2 ∈ Ioo U T}
  derivative : ∀ t ∈ Ioo U T, ∀ z, HasDerivAt (fun x => d (x,t)) (dz (z,t)) z
  bounded : ∀ z t, t ∈ Ioo U T → |d (z,t)| ≤ M
  holder : ParBound {x | x.2 ∈ Ioo U T} 1 α dz M

namespace Drift
variable {U T α M : ℝ} {d : Axial → ℝ} (D : Drift U T α M d)
  {x y : Axial} {s t : ℝ}
include D in
theorem lip (ht : t ∈ Ioo U T) (z z' : ℝ) :
    |d (z,t)-d (z',t)| ≤ M*|z-z'| :=
  mv_abs (g' := fun x => D.dz (x,t)) (D.derivative t ht)
    (fun x => D.holder.value (x,t) ht) z z'

def vector : BoundedDrift where
  U := U
  T := T
  M := M
  time := D.time
  pos := D.pos
  d z t := if t ∈ Ioo U T then d (z,t) else 0
  bound t _ z := by
    split
    · exact D.bounded _ _ ‹_›
    · simpa using D.pos.le
  lip t _ z w := by
    split
    · exact D.lip ‹_› z w
    · simp [mul_nonneg D.pos.le (abs_nonneg (z-w))]
  cont q h := by
    have k := D.continuous.comp (h.prodMk continuousOn_id)
      (show MapsTo (fun t => (q t,id t)) (Ioo U T) {x : Axial | x.2 ∈ Ioo U T}
        from fun _ ht => ht)
    exact k.congr (by intro t ht; simp [ht])

def q := D.vector.shift
def anchored (x : Axial) := d (x.1+D.q x.2,x.2) - d (D.q x.2,x.2)
theorem terminal : D.q T = 0 := D.vector.shift_solves.terminal
theorem solves (ht : t ∈ Ioo U T) : HasDerivAt D.q (-d (D.q t,t)) t := by
  have h : HasDerivAt D.q (-(if t ∈ Ioo U T then d (D.q t,t) else 0)) t :=
    D.vector.shift_solves.derivative t ht
  simpa [ht] using h
theorem unique {p : ℝ → ℝ} (hc : ContinuousOn p (Icc U T))
    (hT : p T = 0) (h : ∀ t ∈ Ioo U T, HasDerivAt p (-d (p t,t)) t) :
    EqOn p D.q (Icc U T) := by
  apply D.vector.unique
  refine ⟨hc,hT,fun t ht => ?_⟩
  change HasDerivAt p (-(if t ∈ Ioo U T then d (p t,t) else 0)) t
  change t ∈ Ioo U T at ht
  simpa [ht] using h t ht

theorem motion (ht : t ∈ Icc U T) : |D.q t| ≤ M*(T-t) := D.vector.shift_small ht

theorem size (hx : x.2 ∈ Ioo U T) : |D.anchored x| ≤ M * |x.1| := by
  simpa [anchored] using D.lip hx (x.1+D.q x.2) (D.q x.2)

theorem osc (hx : x.2 ∈ Ioo U T) (hy : y.2 ∈ Ioo U T) (hxy : pd x y ≤ 1) :
    |D.anchored x - D.anchored y| ≤
      M*pd x y + M*((M+1)*pd x y)^α*|y.1| := by
  let G (z t : ℝ) := d (z+D.q t,t)
  let φ (z : ℝ) := G z x.2-G z y.2
  let ψ (z : ℝ) := D.dz (z+D.q x.2,x.2)-D.dz (z+D.q y.2,y.2)
  have hd (t) (ht : t ∈ Ioo U T) (z) : HasDerivAt (fun r => G r t)
      (D.dz (z+D.q t,t)) z := by
    have he := (D.derivative t ht (z+D.q t)).comp z ((hasDerivAt_id' z).add_const (D.q t))
    simpa only [mul_one,Function.comp_def,G] using he
  have hd' (z) : HasDerivAt φ (ψ z) z := (hd _ hx z).sub (hd _ hy z)
  have k : |x.2-y.2| ≤ pd x y := by
    have g : √|x.2-y.2| ≤ pd x y := le_add_of_nonneg_left (abs_nonneg _)
    rw [← sq_sqrt (abs_nonneg _)]
    exact (pow_le_of_le_one (sqrt_nonneg _) (g.trans hxy) (by decide : (2:ℕ) ≠ 0)).trans g
  have hq : |D.q x.2-D.q y.2| ≤ M * pd x y :=
    (D.vector.shift_lipschitz (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)).trans
      (mul_le_mul_of_nonneg_left k D.pos.le)
  have hk (z : ℝ) : |ψ z| ≤ M*((M+1)*pd x y)^α := by
    have h0 := D.holder.osc (z+D.q x.2,x.2) hx (z+D.q y.2,y.2) hy
    rw [div_one] at h0
    apply h0.trans
    apply mul_le_mul_of_nonneg_left _ D.pos.le
    apply rpow_le_rpow (pd_nn _ _) _ D.exponent.1.le
    simp only [pd,add_sub_add_left_eq_sub]
    unfold pd at hq
    linarith [abs_nonneg (x.1-y.1)]
  have hφ := mv_abs hd' hk y.1 0
  rw [sub_zero] at hφ
  have hz : |G x.1 x.2-G y.1 x.2| ≤ M*pd x y := by
    have h0 := D.lip hx (x.1+D.q x.2) (y.1+D.q x.2)
    rw [add_sub_add_right_eq_sub] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sqrt_nonneg _)) D.pos.le)
  rw [show D.anchored x-D.anchored y = (G x.1 x.2-G y.1 x.2)+(φ y.1-φ 0) by
    simp [anchored,φ,G]; ring]
  exact (abs_add_le _ _).trans (add_le_add hz hφ)

end Drift
end Ricci5.Kummer.Projection
