import Ricci5.KummerA4Simple

/-! # Lower bounds on a periodic lift and their sharp parabolic exponent -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

theorem σ_circ (p : Params) (z : ℝ) : circle (σ p z) := by
  intro t y
  change Real.sqrt (q z (y+2*Real.pi)^2 + _) = _
  rw [q_period z y]; rfl

theorem scale_circ (p : Params) (z r : ℝ) : circle (scale p z r) := by
  intro t y
  change r * (q z (y+2*Real.pi)^2 + _) = _
  rw [q_period z y]; rfl

theorem scale_even (p : Params) (z r : ℝ) : reflected (scale p z r) := by
  intro t y
  simp [scale,q_even]

def Data.floor (d : Data p hz) := min d.m (d.ε / 3^p.k)

theorem Data.floor_pos (d : Data p hz) : 0 < d.floor :=
  lt_min d.near.gap (div_pos d.pos (by positivity))

variable {d : Data p hz} {e : Errors p (.pair z hz)}

theorem Data.Ready.lower_arc (h : d.Ready t) (w : ‖e‖ ≤ d.ε) (y : x ∈ arc) :
    d.floor * σ p z (t,x)^p.k ≤ mag (corePair e) (t,x) := by
  have g : (t,x) ∈ p.strip := h.mem
  rcases dichotomy hz d.r y with ⟨c,b,i⟩|i
  · have u := (d.near.both c b).lower e (w.trans d.small) (t,x) g h.time (h.fit i)
    exact (mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ (σ_nn _ _ _) (σ_le p b _) _)
      (pow_nonneg (σ_nn _ _ _) _) d.near.gap.le).trans u
  calc
    _ ≤ d.ε / 3^p.k * 3^p.k :=
      mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (σ_nn _ _ _) (σ_bound z g h.small) _)
        (pow_nonneg (σ_nn _ _ _) _) (div_nonneg d.pos.le (by positivity))
    _ = d.ε := div_mul_cancel₀ _ (by positivity)
    _ ≤ _ := ((h.outer _ w x i).trans (le_abs_self _)).trans (le_mag _ _ 0)

theorem Data.Ready.lower (h : d.Ready t) (w : ‖e‖ ≤ d.ε) (x : ℝ) :
    d.floor * σ p z (t,x)^p.k ≤ mag (corePair e) (t,x) := by
  obtain ⟨y,i,n,rfl⟩ := circle_repr x
  exact (congrArg (fun b => d.floor * b^p.k) ((σ_circ p z t).zsmul n y)).trans_le
    ((h.lower_arc w i).trans_eq ((mag_correct_circ 1 e t h.mem).zsmul n y).symm)

theorem Data.Ready.rate (h : d.Ready t) (a : 0 < A) (w : ‖e‖ ≤ d.ε*A) (x : ℝ) :
    d.floor*A*(p.T-t)^((p.m:ℝ)+1/2) ≤ mag (corrected A e) (t,x) := by
  rw [←par_k h.time,mag_correct a,mul_comm d.floor,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (par_pos h.time).le (par_le p z (t,x)) _) d.floor_pos.le).trans
      (h.lower (relative_bound a w) x)) a.le

theorem Data.Ready.nonzero (h : d.Ready t) (a : 0 < A) (w : ‖e‖ ≤ d.ε*A) (x : ℝ) :
    0 < mag (corrected A e) (t,x) :=
  (mul_pos (mul_pos d.floor_pos a) (Real.rpow_pos_of_pos (sub_pos.mpr h.time) _)).trans_le
    (h.rate a w x)

end Mirror

end Ricci5.Kummer.Terminal
