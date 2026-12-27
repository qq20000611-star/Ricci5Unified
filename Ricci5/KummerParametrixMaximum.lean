import Ricci5.KummerParametrixBarrier

/-! # Comparison for bounded classical jets without any periodicity assumption -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

theorem penalized (x : z ∈ slab T) (l : K*z.1 < F z) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < corrected F K ε z := by
  have h : 0 < 11*z.1 + ‖z.2‖^2 + 1 := by have := x.1; positivity
  let r := (F z-K*z.1)/(11*z.1 + ‖z.2‖^2 + 1)
  have p : 0 < r := div_pos (sub_pos.mpr l) h
  refine ⟨r,p,?_⟩
  have e : r*(11*z.1 + ‖z.2‖^2 + 1) = F z-K*z.1 := div_mul_cancel₀ _ h.ne'
  rw [corrected,Pi.sub_apply,penalty]
  linarith only [e,p]

theorem attainment (c : ContinuousOn F (slab T)) (b : Bdd (slab T) F M)
    (k : 0 ≤ K) (p : 0 < ε) (x : z ∈ slab T) (v : 0 < corrected F K ε z) :
    ∃ y ∈ slab T, 0 < corrected F K ε y ∧
      ∀ w ∈ slab T, corrected F K ε w ≤ corrected F K ε y := by
  let R := max ‖z.2‖ (Real.sqrt (M/ε))
  let D := Icc 0 T ×ˢ Metric.closedBall (0:E) R
  have g : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have s : z ∈ D := ⟨x,mem_closedBall_zero_iff.mpr (le_max_left _ _)⟩
  have q : ContinuousOn (corrected F K ε) D :=
    (c.mono fun _ h => h.1).sub (show Continuous (penalty K ε) from
      (continuous_const.mul continuous_fst).add
      (continuous_const.mul (continuous_snd.norm.pow 2))).continuousOn
  obtain ⟨y,i,w⟩ := g.exists_isMaxOn ⟨z,s⟩ q
  have m := v.trans_le (w s)
  refine ⟨y,i.1,m,fun j h => ?_⟩
  by_cases a : j ∈ D
  · exact w a
  have l : R < ‖j.2‖ := lt_of_not_ge fun e => a ⟨h,mem_closedBall_zero_iff.mpr e⟩
  have t : M ≤ ‖j.2‖^2 * ε :=
    (div_le_iff₀ p).mp ((Real.sqrt_le_iff.mp
      ((le_max_right _ _).trans l.le)).2)
  have n := mul_nonneg (show 0 ≤ K+11*ε by positivity) h.1
  rw [corrected,Pi.sub_apply,penalty]
  exact le_trans (by linarith only [t,n,(le_abs_self _).trans (b j h)]) m.le

theorem maximum (d : Jets (Icc 0 T) V 2) (c : ContinuousOn (V []) (slab T))
    (b : Bdd (slab T) (V []) M) (g : Initial V) (k : 0 ≤ K)
    (u : ∀ z ∈ slab T, P V z ≤ K) (x : z ∈ slab T) : V [] z ≤ K*z.1 := by
  by_contra! h
  obtain ⟨ε,p,v⟩ := penalized x h
  obtain ⟨y,i,a,l⟩ := attainment c b k p x v
  have e : 0 < y.1 := i.1.lt_of_ne (by
    intro t
    have j := g y.2
    rw [t,Prod.mk.eta] at j
    simp only [corrected,Pi.sub_apply,j,penalty,←t,mul_zero,zero_add,zero_sub] at a
    exact not_lt.mpr (neg_nonpos.mpr (mul_nonneg p.le (sq_nonneg _))) a)
  exact (not_le.mpr (lt_add_of_pos_right _ p)) ((maximum_rate d i e l).trans (u _ i))

end Ricci5.Parametrix
