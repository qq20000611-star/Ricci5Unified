import Ricci5.KummerIndependentPeriods
import Ricci5.KummerPoleEstimates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All 48 real period coordinates vary on one uniform relative ball. Spin is controlled in the full product norm at every derivative order. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

open Metric PoleFrame
namespace IndependentMarking

theorem projected_spin {s : Bool} {u : Tip → Period} {p : Period} (b : Tip)
    (hit : p + u b ∈ domain s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun v : Tip → Period => spin s (p + v b)) u‖ ≤
    ‖iteratedFDeriv ℝ n (spin s) (p + u b)‖ := by
  let L : (Tip → Period) →L[ℝ] Period := ContinuousLinearMap.proj b
  let f := fun q => spin s (p + q)
  let U := (fun q => p + q) ⁻¹' domain s
  have op : IsOpen U := (domain_open s).preimage (continuous_const.add continuous_id)
  have hu : L u ∈ U := hit
  have sm : ContDiffOn ℝ (⊤ : ℕ∞) f U := fun q hq =>
    ((spin_smooth (s:=s) (p:=p+q) hq).comp q (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have pre := op.preimage L.continuous
  have e := L.iteratedFDerivWithin_comp_right (i:=n) sm op.uniqueDiffOn pre.uniqueDiffOn hu (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ pre hu,iteratedFDerivWithin_of_isOpen _ op hu] at e
  change ‖iteratedFDeriv ℝ n (f ∘ L) u‖ ≤ _
  rw [e]
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul]
    exact norm_le_pi_norm v b
  have prod : (∏ _i : Fin n, ‖L‖) ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg _) hL (n:=n)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) prod).trans ?_
  unfold f
  rw [iteratedFDeriv_comp_add_left]
  exact le_rfl

def relativePeriod (a : ℝ) (p u : Tip → Period) (b : Tip) := a^2 • (p b + u b)

theorem relative_periods {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ (ε d : ℝ) (B : ℕ → ℝ), 0 < ε ∧ 0 < d ∧ (∀ n, 0 < B n) ∧
    ∀ a ∈ Ioo (0:ℝ) ε, ∀ p : Tip → Period, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : (Tip → Period) → IndependentMarking) (P : BackgroundScale),
    (∀ v, (M v).atlas = P) ∧
    ∀ u ∈ ball (0:Tip → Period) d, (M u).Realizes (relativePeriod a p u) s ∧
      ∀ b, p b + u b ∈ domain (s b) ∧ magnitude (p b+u b) ∈ Ioo (c/2) (2*C) ∧
        magnitude (relativePeriod a p u b) ∈ Ioo (a^2*(c/2)) (a^2*(2*C)) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (fun v => ((M v).tip b).rotation) u ∧
        ∀ n, ‖iteratedFDeriv ℝ n (fun v => ((M v).tip b).rotation) u‖ ≤ B n := by
  obtain ⟨η,hη,solve⟩ := prescribed_frames
  obtain ⟨d,B,hd,bp,get⟩ := uniform_spin hc hC
  refine ⟨Real.sqrt (η/(2*C)),d,B,Real.sqrt_pos.mpr (by positivity),hd,bp,?_⟩
  intro a ha p hp
  have ap := pow_pos ha.1 2
  have fit : a^2 * (2*C) < η := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*C)).mp
    exact (Real.lt_sqrt ha.1.le).mp ha.2
  choose s inc using fun b => get (p b) (hp b)
  let U := ball (0:Tip → Period) d
  have hit (u : Tip → Period) (hu : u ∈ U) (b : Tip) : p b + u b ∈ ball (p b) d := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact (norm_le_pi_norm u b).trans_lt (mem_ball_zero_iff.mp hu)
  have bounds (u : Tip → Period) (hu : u ∈ U) (b : Tip) :
      magnitude (relativePeriod a p u b) ∈ Ioo (a^2*(c/2)) (a^2*(2*C)) := by
    rw [relativePeriod,magnitude_scale _ ap]
    have both := (inc b _ (hit u hu b)).2.1
    exact ⟨mul_lt_mul_of_pos_left both.1 ap,mul_lt_mul_of_pos_left both.2 ap⟩
  have existsM (u) (hu : u ∈ U) := solve (relativePeriod a p u) s
    (fun b => (PoleFrame.scale (inc b _ (hit u hu b)).1 ap).1)
    (fun b => (bounds u hu b).2.trans fit)
  let v : Period := ![a^2*(2*C),0,0]
  have pos : 0 < a^2 * (2*C) := by positivity
  have len : magnitude v = a^2*(2*C) := by simp [mag,v,Real.sqrt_sq pos.le]
  obtain ⟨f,_,hf⟩ := cover (pos.trans_eq len.symm)
  obtain ⟨N,hn⟩ := solve (fun _ => v) (fun _ => f) (fun _ => hf) (fun _ => len.trans_lt fit)
  let P := (N.tip 0).scale
  have upper : Real.pi * P.a^2 = a^2*(2*C) := (hn 0).2.1.trans len
  have all (u) : ∃ M : IndependentMarking, M.atlas = P ∧
      (u ∈ U → M.Realizes (relativePeriod a p u) s) := by
    by_cases hu : u ∈ U
    · obtain ⟨m,hm⟩ := existsM u hu
      have covers (b : Tip) : (m.tip b).scale.S ≤ P.S := by
        apply (pow_le_pow_iff_left₀ (m.tip b).scale.hS.le P.hS.le (by decide : 4≠0)).mp
        rw [(hm b).2.2.1,show P.S^4 = P.a from (hn 0).2.2.1]
        apply (pow_le_pow_iff_left₀ (m.tip b).scale.ha.le P.ha.le (by decide : 2≠0)).mp
        apply le_of_mul_le_mul_left _ Real.pi_pos
        rw [(hm b).2.1,upper]
        exact (bounds u hu b).2.le
      let M : IndependentMarking := ⟨m.tip,P,covers⟩
      refine ⟨M,rfl,fun _ b => ⟨(hm b).1,(hm b).2.1,(hm b).2.2.1,?_⟩⟩
      intro side i
      rw [M.period]
      exact (m.period b side i).symm.trans ((hm b).2.2.2 side i)
    · exact ⟨⟨fun _ => N.tip 0,P,fun _ => le_rfl⟩,rfl,fun h => (hu h).elim⟩
  choose M fixed spec using all
  refine ⟨s,M,P,fixed,fun u hu => ⟨spec u hu,?_⟩⟩
  intro b
  have germ : (fun v => ((M v).tip b).rotation) =ᶠ[𝓝 u]
      fun v : Tip → Period => spin (s b) (p b + v b) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    exact (spec v hv b).1.trans (PoleFrame.scale (inc b _ (hit v hv b)).1 ap).2
  have q := inc b _ (hit u hu b)
  refine ⟨q.1,q.2.1,bounds u hu b,?_,?_⟩
  · have sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Tip → Period => p b + v b) u :=
      contDiffAt_const.add (contDiffAt_apply ℝ Period b u)
    have sh : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Tip → Period => spin (s b) (p b + v b)) u :=
      (spin_smooth q.1).comp (f:=fun v : Tip → Period => p b + v b) u sm
    exact sh.congr_of_eventuallyEq germ
  · intro n
    rw [(germ.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds]
    exact (projected_spin (u:=u) b q.1 n).trans (q.2.2 n)

end IndependentMarking

end Ricci5.Kummer.Forms
