import Ricci5.KummerA4Lower

/-! # Both sharp circle minima, attained at a common point -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

theorem min_lift {f : ℝ → ℝ} (h : Function.Periodic f (2*Real.pi))
    (k : ContinuousOn f arc) : ∃ x ∈ arc, IsMinOn f univ x := by
  obtain ⟨x,a,m⟩ := isCompact_Icc.exists_isMinOn
    (show arc.Nonempty from ⟨0,abs_le.mp (by simpa using Real.pi_pos.le)⟩) k
  refine ⟨x,a,?_⟩
  intro y _
  obtain ⟨v,i,n,rfl⟩ := circle_repr y
  exact (m i).trans_eq (h.zsmul n v).symm

theorem sqrt_rate {B u v : ℝ} (h : 0 ≤ B) (a : 0 ≤ A) (j : 0 ≤ u) :
    Real.sqrt (B*A*u^v) = Real.sqrt B * Real.sqrt A * u^(v/2) := by
  rw [Real.sqrt_mul (mul_nonneg h a),Real.sqrt_mul h,
    Real.sqrt_eq_rpow (u^v),←Real.rpow_mul j,div_eq_mul_one_div v]

structure Minima (p : Params) (W : Phase) (A t m C x : ℝ) : Prop where
  rep : x ∈ arc
  minimal : IsMinOn (fun y => mag W (t,y)) univ x
  half_minimal : IsMinOn (fun y => halfScale W (t,y)) univ x
  lo : m*A*(p.T-t)^((p.m:ℝ)+1/2) ≤ mag W (t,x)
  hi : mag W (t,x) ≤ C*A*(p.T-t)^((p.m:ℝ)+1/2)
  half_lo : Real.sqrt m * Real.sqrt A * (p.T-t)^((p.m:ℝ)/2+1/4) ≤ halfScale W (t,x)
  half_hi : halfScale W (t,x) ≤ Real.sqrt C * Real.sqrt A * (p.T-t)^((p.m:ℝ)/2+1/4)

theorem minima {W : Phase} (l : t < p.T) (i : x ∈ arc) (j : IsMinOn (fun y => mag W (t,y)) univ x)
    (b : 0 < m) (d : 0 < C) (a : 0 < A)
    (v : m*A*(p.T-t)^((p.m:ℝ)+1/2) ≤ mag W (t,x))
    (w : mag W (t,x) ≤ C*A*(p.T-t)^((p.m:ℝ)+1/2)) :
    Minima p W A t m C x := by
  have g := sub_nonneg.mpr l.le
  have e : ((p.m:ℝ)+1/2)/2 = (p.m:ℝ)/2+1/4 := by ring
  refine ⟨i,j,fun _ u => Real.sqrt_le_sqrt (j u),v,w,?_,?_⟩
  · simpa only [halfScale,sqrt_rate b.le a.le g,e] using Real.sqrt_le_sqrt v
  simpa only [halfScale,sqrt_rate d.le a.le g,e] using Real.sqrt_le_sqrt w

theorem Data.minima (d : Data p hz) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A →
      ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε*A →
      ∃ x, Minima p (corrected A e) A t d.floor C x := by
  obtain ⟨y,l⟩ := rootsH_nonempty p.speed p.n (by have := p.n_ge; omega)
  obtain ⟨C,j,w⟩ := root_upper_late (Pattern.pair z hz).atCenter l d.pos.le
  refine ⟨C,j,?_⟩
  filter_upwards [d.ready,w] with t h k A a e v
  have s : ContinuousOn (fun x => mag (corrected A e) (t,x)) arc :=
    (mag_correct_cont A e).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => h.mem)
  obtain ⟨x,i,f⟩ := min_lift (mag_correct_circ A e t h.mem) s
  exact ⟨x,Mirror.minima h.time i f d.floor_pos j a (h.rate a v x)
    ((f (mem_univ _)).trans (k A a e v))⟩

end Mirror

end Ricci5.Kummer.Terminal
