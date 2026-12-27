import Ricci5.KummerA4PullHolder
import Ricci5.KummerA5SmoothCoefficients

/-! # Exact unit principal coefficient and first-order drift on every weighted cylinder -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

variable {φ : Motion} {hz : φ.z ∈ Ioo 0 Real.pi}

theorem window_size (a : Centre p c u) (i : v ∈ window p c u) : |v.2-c| ≤ 2*p.R :=
  (a.box i).space.trans (mul_le_mul_of_nonneg_left a.small.le (by norm_num))

theorem Aligned.local_top (a : Aligned p A B G M r φ)
    (l : (Pattern.pair φ.z hz).atEvent c) (h : Centre p c u) (i : v ∈ window p c u) :
    φ.top A v = 1 := by
  have n := window_size h i
  have y := a.flat c l v i.1 n
  rcases l with rfl|rfl
  · exact (φ.exact_right (A:=A) (B:=B) (u:=v) (a.right _ n)).2.1.trans y
  exact (φ.exact_left (A:=A) (B:=B) (u:=v) (a.left _ n) a.drift.odd i.1).2.1.trans y

theorem Aligned.local_drift (a : Aligned p A B G M r φ)
    (l : (Pattern.pair φ.z hz).atEvent c) :
    LocalF p c (φ.drift A B) 1 (2*cost p M) := by
  intro u h
  rcases l with rfl|rfl
  · apply (a.path.localF a.drift h).congr
    intro v i
    exact (φ.exact_right (A:=A) (B:=B) (u:=v) (a.right _ (window_size h i))).2.2.symm
  apply ((a.path.reflect a.drift.odd).localF a.drift h).congr
  intro v i
  exact (φ.exact_left (A:=A) (B:=B) (u:=v)
    (a.left _ (window_size h i)) a.drift.odd i.1).2.2.symm

variable {ι : Type} {P : Coefficients ι}

theorem Aligned.local_coefficients (a : Aligned p P.A P.B G M r φ) (j : p.a = 1)
    (k : 0 ≤ K) (f : ∀ i l, GlobalF p ((φ.system P).C i l) K) :
    (φ.system P).Local p (.pair φ.z hz) (2*cost p M+K) := by
  have n := cost_nn p a.drift.nn
  intro c b u h
  refine ⟨?_,(a.local_drift b h).mono h.pos (by linarith),fun i l =>
    ((f i l).unweighted k _ h).mono h.pos (by linarith)⟩
  apply ((Source.zero _ _ _ _).mono h.pos (by positivity)).congr
  intro v i
  change 0 = φ.top P.A v - p.a
  rw [a.local_top b h i,j,sub_self]

end Anchor

end Ricci5.Kummer.Terminal
