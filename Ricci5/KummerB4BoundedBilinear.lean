import Ricci5.KummerB4Renormalize
import Ricci5.KummerB4SmoothDiff

/-! # Products, evaluation and contractions in Hölder bounds -/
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

namespace H
theorem normalize_pair {P : E → F → G}
    (h : H d w f) (k : H d u l)
    (smooth : ContDiff ℝ 1 (fun z : E × F => P z.1 z.2))
    (scale : ∀ (a b : ℝ) x y, P (a • x) (b • y) = (a*b) • P x y) :
    H d (w*u) (fun x => P (f x) (l x)) := by
  have p := ((h.normalize.pair k.normalize).smooth smooth).scale
    (u:=w*u) (fun i => mul_nonneg (h.nonneg i) (k.nonneg i))
  rw [mul_one] at p
  refine p.congr fun x => ?_
  simp only [scaleBy,Pi.mul_apply,←scale,h.recover,k.recover]

theorem smul {r : Points I → ℝ} (h : H d w r) (k : H d u f) :
    H d (w*u) (fun x => r x • f x) := by
  apply h.normalize_pair (P:=fun t v => t • v) k (by fun_prop)
  intro a b x y; simp only [smul_eq_mul]; module

theorem mul {r s : Points I → ℝ} (h : H d w r) (k : H d u s) :
    H d (w*u) (fun x => r x * s x) := h.smul k

theorem eval {M : Points I → Lin E F} (h : H d w M) (k : H d u f) :
    H d (w*u) (fun x => M x (f x)) := by
  apply h.normalize_pair (P:=fun L v => L v) k (by fun_prop)
  intro a b L x
  rw [smul_apply,map_smul,smul_smul]

theorem linear (h : H d w f) (A : Lin E F) : H d w (fun x => A (f x)) := by
  simpa only [one_mul] using (const d A).eval h

theorem fst {z : Points I → E × F} (h : H d w z) : H d w (fun x => (z x).1) :=
  h.linear (ContinuousLinearMap.fst ℝ E F)

theorem snd {z : Points I → E × F} (h : H d w z) : H d w (fun x => (z x).2) :=
  h.linear (ContinuousLinearMap.snd ℝ E F)

end H

end Ricci5.Kummer.Residual
