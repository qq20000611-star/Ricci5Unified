import Ricci5.CoreJets

/-! Moving-point version of the small two-jet perturbation estimate.
The bound can depend on the chosen sequence of points. -/
noncomputable section
open Filter Topology
namespace Ricci5
variable {d : ℕ}
local notation "D" => LocalMetric.partialDeriv

theorem SpatialJet.eval_continuous (op : SpatialJet d) {f : CoordinateSpace d → ℝ}
    (h : ContDiff ℝ 2 f) : Continuous (op.eval f) := by
  have hd (i : Fin d) : ContDiff ℝ 1 (D f i) :=
    (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  cases op with
  | value => exact h.continuous
  | first i => exact (hd i).continuous
  | second i j => exact (contDiff_one_iff_fderiv.mp (hd i)).2.clm_apply continuous_const

theorem MetricTwoJetLimit.of_moving_error {x : ℕ → CoordinateSpace d} {p : CoordinateSpace d}
    {g e : ℕ → CoordinateSpace d → CoordinateMatrix d}
    {model : CoordinateSpace d → CoordinateMatrix d} {b : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 p))
    (hm : ∀ i j, ContDiff ℝ 2 (fun y => model y i j))
    (assembly : ∀ᶠ n in atTop, g n =ᶠ[𝓝 (x n)] fun y => model y + e n y)
    (he : ∀ᶠ n in atTop, JetBoundAt (x n) (e n) (b n)) (hb : Tendsto b atTop (𝓝 0)) :
    MetricTwoJetLimit atTop x p g model := by
  have comp (i j : Fin d) :
      ∀ᶠ n in atTop, (fun y => g n y i j) =ᶠ[𝓝 (x n)] fun y => model y i j + e n y i j :=
    assembly.mono fun _ hn => hn.mono fun _ hy => congrArg (fun A : CoordinateMatrix d => A i j) hy
  have reg (i j : Fin d) : ∀ᶠ n in atTop, ContDiffAt ℝ 2 (fun y => g n y i j) (x n) := by
    filter_upwards [comp i j, he] with n eqn bound
    exact ((hm i j).contDiffAt.add (bound.smooth i j)).congr_of_eventuallyEq eqn
  have lim (op : SpatialJet d) (i j : Fin d) :
      Tendsto (fun n => op.eval (fun y => g n y i j) (x n)) atTop
        (𝓝 (op.eval (fun y => model y i j) p)) := by
    have z : Tendsto (fun n => op.eval (fun y => e n y i j) (x n)) atTop (𝓝 0) :=
      squeeze_zero_norm' (he.mono fun _ h => h.bound op i j) hb
    have h := (((op.eval_continuous (hm i j)).tendsto _).comp hx).add z
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [comp i j, he] with n eqn bound
    rw [op.eval_congr eqn,op.eval_add (hm i j).contDiffAt (bound.smooth i j)]
    rfl
  constructor
  · intro i j
    exact ⟨lim .value i j,(reg i j).mono fun _ ht => ht.differentiableAt (by norm_num),
      (hm i j).differentiable (by norm_num) _,fun k => lim (.first k) i j⟩
  · intro k i j
    exact ⟨lim (.first k) i j,(reg i j).mono fun _ ht => SpatialJet.partial_differentiable ht k,
      SpatialJet.partial_differentiable (hm i j).contDiffAt k,fun m => lim (.second k m) i j⟩

end Ricci5
