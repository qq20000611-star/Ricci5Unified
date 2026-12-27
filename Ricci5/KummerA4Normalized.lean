import Ricci5.KummerA4Variation

/-! # Closed unit cylinders, physical derivatives, and slow scales for the corrected pair -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

variable {d : Data p hz} {e : Errors p (.pair z hz)}

theorem Aperture.slow (a : Aperture d C r) (b : Bounds d C)
    (h : d.Ready t) (j : 0 < A) (w : ‖e‖ ≤ d.ε*A) (x : ℝ) :
    Slow p (corrected A e) (t,x) (scale p z r (t,x)) := by
  have i : (t,x) ∈ p.strip := h.mem
  have k := σ_pos z (u:=(t,x)) h.time
  have l := scale_pos z a.pos (u:=(t,x)) h.time
  have v := a.fit_gauge h x
  have s := v.trans (mul_le_of_le_one_left k.le p.aperture.2)
  have n := mul_pos b.pos j
  have q := relative_bound j w
  have g : Compressed p (σ p z (t,x)) (scale p z r (t,x)) (C*A)
      (mag (corrected A e) (t,x)) := by
    intro y f
    have u : 16*(C*A)*r ≤ A*d.floor := by
      linarith only [mul_le_mul_of_nonneg_left a.variation j.le]
    apply (compress_scale (p:=p) k l s (scale_eq _ _ i) n.le u f).trans
    rw [mag_correct j,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.lower q x) j.le) (by norm_num)
  apply g.slow k l n.le i (fun i => (corrected_regular A e i).forward.deriv)
  intro y
  have o := (b.full t h _ (q.trans d.small) x y).restrict
    (cyl_inc p (t,x) (by positivity) v)
  rw [correct_scale j,Pi.smul_apply,mul_comm C]
  simpa only [abs_of_pos j] using o.smul A

structure Normalized (p : Params) (z r : ℝ) (W : Phase) (u : Point) : Prop where
  pos : 0 < scale p z r u
  positive : 0 < halfScale W u
  control : Slow p W u (scale p z r u)
  gradient : slotMag W .z u ≤ 2*(3*mag W u)/scale p z r u
  second : slotMag W .zz u + slotMag W .t u ≤ 4*(3*mag W u)/scale p z r u^2
  fit : ∀ v, Close u v (scale p z r u) → v.1 ≤ u.1 →
    v ∈ cyl p u (2*scale p z r u)
  compare : ∀ v, Close u v (scale p z r u) → v.1 ≤ u.1 →
    scale p z r u/2 ≤ scale p z r v ∧ scale p z r v ≤ 2*scale p z r u ∧
    halfScale W u/2 ≤ halfScale W v ∧ halfScale W v ≤ 2*halfScale W u

theorem Aperture.normalized (a : Aperture d C r) (b : Bounds d C)
    (h : Safe d t) (j : 0 < A) (w : ‖e‖ ≤ d.ε*A) (x : ℝ) :
    Normalized p z r (corrected A e) (t,x) := by
  have s := h.toReady
  have k := a.slow b s j w x
  have l := scale_pos z a.pos (u:=(t,x)) h.time
  have m : (t,x) ∈ p.strip := h.mem
  have g := k.norm.zero (cyl_self m (by positivity)) l
  have q : scale p z r (t,x) < 2*scale p z r (t,x) := by linarith
  have f (v) (y : Close (t,x) v (scale p z r (t,x))) (i : v.1 ≤ t) :
      v ∈ cyl p (t,x) (2*scale p z r (t,x)) := by
    have u := y.inc q.le
    exact ⟨a.in_strip h x u i,y.space.trans_lt q,sub_nonneg.mpr i,
      (le_abs_self _).trans u.symm.time⟩
  refine ⟨l,Real.sqrt_pos.mpr (s.nonzero j w _),k,g.1,g.2,f,fun v y i => ?_⟩
  have o := scale_compare z a.pos a.tiny (a.unit s x) (y.inc q.le)
  exact ⟨o.1,o.2,k.half v (f v y i)⟩

end Mirror

end Ricci5.Kummer.Terminal
