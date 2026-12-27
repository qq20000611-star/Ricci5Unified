import Ricci5.KummerA6Difference
import Ricci5.KummerA6Gronwall

/-! # Energy identity and zero-data uniqueness for a weak evolution -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Young
open Sewing
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b x y z γ β C D : ℝ} {f : ℝ → E} {g : ℝ → F}

variable {J K : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K] {u : ℝ → J} {v : ℝ → K}
  {ι : J →L[ℝ] E} {κ : K →L[ℝ] F} {R : ℝ → J →L[ℝ] ℝ} {S : ℝ → K →L[ℝ] ℝ}
  {B : E →L[ℝ] F →L[ℝ] ℝ}

variable {P : E →L[ℝ] E →L[ℝ] ℝ} {M : ℝ} {w : ℝ → J} {U : ℝ → J →L[ℝ] ℝ}

structure Energy (P : E →L[ℝ] E →L[ℝ] ℝ) (ι : J →L[ℝ] E) : Prop where
  sym : P.flip = P
  pos : ∀ w : J, w ≠ 0 → 0 < P (ι w) (ι w)

theorem Tested.square (j : Tested a b P ι (ι ∘ u) R)
    (h : Path a b γ C (ι ∘ u)) (p : 1 < γ+γ) (c : ContinuousOn u (Icc a b))
    (q : Energy P ι) (i : x ∈ Ioo a b) :
    HasDerivAt (fun t => P (ι (u t)) (ι (u t))) (2 * R x (u x)) x := by
  rw [two_mul]
  exact j.deriv (by rw [q.sym]; exact j) h h p c c i

theorem Energy.zero (q : Energy P ι) (j : Tested a b P ι (ι ∘ u) R)
    (h : Path a b γ C (ι ∘ u)) (p : 1 < γ+γ) (c : ContinuousOn u (Icc a b))
    (e : u a = 0) (r : ∀ t ∈ Ioo a b, R t (u t) ≤ M * P (ι (u t)) (ι (u t))) :
    ∀ x ∈ Icc a b, u x = 0 := by
  intro x k
  by_contra l
  have v : ContinuousOn (fun t => P (ι (u t)) (ι (u t))) (Icc a b) :=
    (P.continuous.comp_continuousOn h.cont).clm_apply h.cont
  refine (q.pos _ l).not_ge (Time.zero (g:=fun t => 2 * R t (u t)) (M:=2*M) v
    (by simp [e]) (fun _ i => j.square h p c q i) ?_ x k)
  intro t z
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (r _ z) (by norm_num)

theorem Energy.unique (q : Energy P ι)
    (j : Tested a b P ι (ι ∘ u) R) (l : Tested a b P ι (ι ∘ w) U)
    (h : Path a b γ C (ι ∘ u)) (k : Path a b γ D (ι ∘ w)) (p : 1 < γ+γ)
    (c : ContinuousOn u (Icc a b)) (d : ContinuousOn w (Icc a b)) (e : u a = w a)
    (r : ∀ t ∈ Ioo a b, (R t - U t) (u t - w t) ≤ M * P (ι (u t-w t)) (ι (u t-w t))) :
    EqOn u w (Icc a b) := by
  intro x v
  obtain ⟨g,f⟩ := j.diff l (v.1.trans v.2) h k
  exact sub_eq_zero.mp (q.zero g f p (c.sub d) (sub_eq_zero.mpr e) r x v)

end Young

end Ricci5.A6
