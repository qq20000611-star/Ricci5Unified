import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Finite sampling of the first jets on one fixed compact truncation -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open Metric
variable {D I : Type*} [PseudoMetricSpace D] [CompactSpace D]

/-- The domain may also be a finite disjoint union of compact chart boxes.
A time square-root enters the distance, so the first spatial jets are
Lipschitz with respect to this distance on each fixed strip. -/
def BoundedJets (f : I → D → ℝ) (C : ℝ) :=
  (∀ i x, |f i x| ≤ C) ∧ (∀ i x y, |f i x - f i y| ≤ C * dist x y)

variable {f : I → D → ℝ} {C α : ℝ}
theorem BoundedJets.net (h : BoundedJets f C) (hc : 0 < C) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : Set I, t.Finite ∧ ∀ i, ∃ j ∈ t, ∀ x, |f i x - f j x| ≤ δ := by
  classical
  obtain ⟨d,_,df,cover⟩ := (isCompact_univ (X:=D)).finite_cover_balls
    (show 0 < δ/(3*C) by positivity)
  let := df.fintype
  let map : I → (d → ℝ) := fun i x => f i x.val
  have b : range map ⊆ closedBall 0 C := by
    rintro _ ⟨i,rfl⟩
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hc.le]
    exact fun x => (Real.norm_eq_abs _).trans_le (h.1 i x.val)
  obtain ⟨v,sub,fin,cov⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall _ _).totallyBounded.subset b) (δ/3) (by positivity)
  choose pick ep using fun y : v => sub y.property
  let := fin.fintype
  refine ⟨range pick,finite_range _,fun i => ?_⟩
  obtain ⟨u,hu⟩ := mem_iUnion.mp (cov (mem_range_self i))
  obtain ⟨uv,close⟩ := mem_iUnion.mp hu
  let a : v := ⟨u,uv⟩
  refine ⟨pick a,mem_range_self a,fun x => ?_⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (cover (mem_univ x))
  obtain ⟨yd,xy⟩ := mem_iUnion.mp hy
  have m : |f i y - f (pick a) y| ≤ δ/3 := by
    have eq : dist (map i) (map (pick a)) ≤ δ/3 := by
      rw [ep]; exact (mem_ball.mp close).le
    rw [dist_eq_norm_sub,pi_norm_le_iff_of_nonneg (by positivity)] at eq
    exact (Real.norm_eq_abs _).symm.trans_le (eq ⟨y,yd⟩)
  have t (j) : |f j x - f j y| ≤ δ/3 := by
    refine (h.2 j x y).trans ?_
    have e := (lt_div_iff₀ (by positivity : 0 < 3*C)).mp (mem_ball.mp xy)
    linarith
  rw [abs_le] at m ⊢
  constructor <;> linarith [abs_le.mp (t i),abs_le.mp (t (pick a))]

theorem BoundedJets.interpolate (h : BoundedJets f C) (hc : 0 < C)
    (ha : 0 < α) (hb : α < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Set I, t.Finite ∧ ∀ i, ∃ j ∈ t,
      (∀ x, |f i x - f j x| ≤ ε) ∧
      ∀ x y, |(f i x - f j x) - (f i y - f j y)| ≤ ε * dist x y ^ α := by
  have l : Tendsto (fun r : ℝ => 2*C*r^(1-α)) (𝓝[>] 0) (𝓝 0) := by
    have b := sub_pos.mpr hb
    simpa [Real.zero_rpow b.ne'] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
        ((tendsto_id (α:=ℝ) (x:=𝓝 0)).rpow_const (p:=1-α) (Or.inr b.le))).const_mul (2*C)
  obtain ⟨r,sl,hr⟩ := ((l.eventually (gt_mem_nhds he)).and self_mem_nhdsWithin).exists
  change 0 < r at hr
  change 2*C*r^(1-α) < ε at sl
  let δ := min ε (ε*r^α/2)
  obtain ⟨t,fin,e⟩ := h.net hc (show 0 < δ by unfold δ; positivity)
  refine ⟨t,fin,fun i => ?_⟩
  obtain ⟨j,u,g⟩ := e i
  refine ⟨j,u,fun x => (g x).trans (min_le_left ..),fun x y => ?_⟩
  rcases le_or_gt r (dist x y) with a|a
  · apply (abs_sub _ _).trans
    refine (add_le_add (g x) (g y)).trans ?_
    have c : δ ≤ ε*r^α/2 := min_le_right ..
    linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le a ha.le) he.le]
  have m : |(f i x - f j x) - (f i y - f j y)| ≤ 2*C*dist x y := by
    rw [show f i x - f j x - (f i y - f j y) = (f i x - f i y) - (f j x - f j y) by ring]
    exact (abs_sub _ _).trans ((add_le_add (h.2 i x y) (h.2 j x y)).trans_eq (by ring))
  apply m.trans
  rcases lt_or_eq_of_le (dist_nonneg (x:=x) (y:=y)) with z|z
  · have b := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z.le a.le (sub_pos.mpr hb).le)
      (by positivity : 0 ≤ 2*C)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (b.trans sl.le) (by positivity : 0 ≤ dist x y^α))
    rw [mul_assoc (2*C),← Real.rpow_add z,sub_add_cancel,Real.rpow_one]
  rw [← z,mul_zero]
  positivity
end Ricci5.Kummer.MovingCap
