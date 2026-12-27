import Ricci5.KummerB4Nearby

/-! # Uniform estimates for a smooth homogeneous expression with varying coefficients -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}
variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem H.unit_near (h : H d w f) (k : H d w g) (hu : ∀ i, 0 ≤ u i)
    (z : H d (w*u) (fun x => f x-g x)) : Nearby d u (unitPart w f) (unitPart w g) := by
  refine ⟨h.normalize,k.normalize,?_⟩
  have r := z.scale (u:=w⁻¹) (fun i => inv_nonneg.mpr (h.nonneg i))
  apply (r.mono (u:=u) ?_).congr
  · intro x; simp [unitPart,scaleBy,smul_sub]
  intro i
  simp only [Pi.mul_apply,Pi.inv_apply]
  by_cases e : w i = 0
  · simpa [e] using hu i
  rw [inv_mul_cancel_left₀ e]

structure Homogeneous (n : ℕ) (P : E → F → G) : Prop where
  smooth : ContDiff ℝ 2 (fun x : E × F => P x.1 x.2)
  scale : ∀ x y (s : ℝ), P x (s • y) = (s^n) • P x y

namespace Homogeneous
variable {n : ℕ} {P : E → F → G} (p : Homogeneous n P)
include p
theorem bound (a : H d 1 f) (h : H d w l) :
    H d (w^n) (fun x => P (f x) (l x)) := by
  have r := ((a.pair h.normalize).smooth (p.smooth.of_le (by norm_num))).scale
    (u:=w^n) (fun i => pow_nonneg (h.nonneg i) n)
  rw [mul_one] at r
  refine r.congr fun x => ?_
  simp only [scaleBy,Pi.pow_apply,←p.scale,h.recover]

theorem diff {m : Points I → F} (e : Nearby d u f g) (a : H d w l) (b : H d w m)
    (c : H d (w*u) (fun x => l x - m x)) :
    H d (w^n*u) (fun x => P (f x) (l x) - P (g x) (m x)) := by
  have r := ((e.pair (a.unit_near b e.dist.nonneg c)).map p.smooth).dist.scale
    (u:=w^n) (fun i => pow_nonneg (a.nonneg i) n)
  refine r.congr fun x => ?_
  simp only [scaleBy,Pi.pow_apply,smul_sub,←p.scale,a.recover,b.recover]

theorem coefficients (e : Nearby d u f g) (h : H d w l) :
    H d (w^n*u) (fun x => P (f x) (l x) - P (g x) (l x)) := by
  apply p.diff e h h
  simpa only [sub_self] using H.zero (E:=F) d
    (w:=w*u) (fun i => mul_nonneg (h.nonneg i) (e.dist.nonneg i))

end Homogeneous

end Ricci5.Kummer.Residual
