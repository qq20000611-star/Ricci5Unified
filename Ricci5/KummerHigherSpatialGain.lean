import Ricci5.KummerWeightedSpatialGain
import Ricci5.KummerCylinderControl
import Ricci5.KummerSpatialCommutation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Interior estimates of arbitrary finite order. The radii and constants
are fixed before selecting a chart, a parameter, a weight or a solution.
In particular the derivative of the operator is included at each step. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Spatial
open LocalMetric.ShiftedSlice (roughOne)
set_option synthInstance.maxSize 8192
local instance higherJet1 : NormedAddCommGroup FullJet := inferInstance
local instance higherJet2 : NormedSpace ℝ FullJet := inferInstance
local instance higherJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance higherJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X → E} {t ρ δ α : ℝ} {g : (ℝ × X) → MetricField}

theorem SmoothMetricBox.shrink_space (h : SmoothMetricBox S o t ρ δ g) {r : ℝ}
    (le : r ≤ δ) : SmoothMetricBox S o t ρ r g := by
  have sub : chartCylinder S o t ρ r ⊆ chartCylinder S o t ρ δ :=
    fun _ hz => ⟨hz.1,hz.2.1,closedBall_subset_closedBall le hz.2.2⟩
  exact ⟨h.compact,h.centers,h.radius,fun z hz => h.smooth z (sub hz),
    fun z hz => h.pos z (sub hz)⟩

set_option maxHeartbeats 4500000 in
theorem SmoothMetricBox.higher_spatial_gain
    (h : SmoothMetricBox S o t ρ δ g) (hd : 0 < δ) (le : δ ≤ 1/2)
    (ha : 0 < α) (hb : α < 1) (B J : ℝ) (k : ℕ) :
    ∃ s C : ℝ, 0 < s ∧ s < δ/2 ∧ 0 < C ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ,
      ∀ (a : ℝ), 0 < a → ∀ u : E → E, OnBall u (o q) (δ/2) α (B*a) →
      (∀ j, Control (closedBall (o q) (δ/2)) α k (fun x => roughOne (g (b,q)) u x j) (J*a)) →
      ContDiffOn ℝ (k+2 : ℕ) u (ball (o q) s) ∧
      Control (closedBall (o q) s) α k (fullJet u) (C*a) := by
  induction k generalizing δ B J with
  | zero =>
    refine ⟨δ/4,2*|B|+1,by positivity,by linarith,by positivity,?_⟩
    intro q hq b hit a ap u init _
    obtain ⟨val,osc⟩ := init.fullJet_holder_bound (half_pos hd) (by linarith) ha hb
    have nn := (norm_nonneg _).trans (init.value (o q) (mem_closedBall_self (half_pos hd).le))
    have base : Osc (closedBall (o q) (δ/2)) α (fullJet u) (2*(B*a)) :=
      ⟨by positivity,val,osc⟩
    have sub := closedBall_subset_closedBall (x:=o q) (show δ/4 ≤ δ/2 by linarith)
    constructor
    · intro x hx
      simpa using (init.reg x (sub (ball_subset_closedBall hx))).contDiffWithinAt
        (s:=ball (o q) (δ/4))
    · rw [Control]
      apply base.mono sub
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) ap.le
  | succ n ih =>
    obtain ⟨s₁,C₁,p₁,l₁,c₁,one⟩ := h.weighted_spatial_gain hd le ha hb B J
    obtain ⟨s₂,C₂,p₂,l₂,c₂,orig⟩ := ih h hd le B J
    obtain ⟨M,mp,coef⟩ := h.coefficient_control ha hb le (n+1)
    let r := min s₁ s₂
    have rp : 0 < r := lt_min p₁ p₂
    have r₁ : r ≤ s₁ := min_le_left _ _
    have r₂ : r ≤ s₂ := min_le_right _ _
    have rd : r < δ/2 := r₁.trans_lt l₁
    have rd' : r < δ := rd.trans (half_lt_self hd)
    obtain ⟨s,C,sp,ls,cp,next⟩ := ih (h.shrink_space rd'.le) rp (rd'.le.trans le)
      C₁ (J+2^(n+1)*M*C₂)
    refine ⟨s,max C C₂,sp,ls.trans (show r/2 < δ/2 by linarith),cp.trans_le (le_max_left _ _),?_⟩
    intro q hq b hit a ap u init rhs
    obtain ⟨sm,du⟩ := one q hq b hit a ap u init (fun j => (rhs j).derivative)
    have jet := (orig q hq b hit a ap u init (fun j => (rhs j).drop)).2
    have sr := ls.trans (half_lt_self rp)
    have inn := closedBall_subset_ball (x:=o q) ((half_lt_self rp).trans_le r₁)
    have reg (x) (hx : x ∈ ball (o q) s₁) : ContDiffAt ℝ 3 u x :=
      sm.contDiffAt (isOpen_ball.mem_nhds hx)
    have gain (v : E) (hv : ‖v‖ ≤ 1) :
        ContDiffOn ℝ (n+2 : ℕ) (dir v u) (ball (o q) s) ∧
        Control (closedBall (o q) s) α n (fullJet (dir v u)) (C*a) := by
      apply next q hq b hit a ap (dir v u) (du v hv _ ((half_lt_self rp).trans_le r₁))
      intro j
      have f := ((rhs j).step hv).mono (closedBall_subset_closedBall (show r/2 < δ/2 by linarith).le) le_rfl
      have A := coef q hq b hit j
      have dA := (A.step hv).mono
        (closedBall_subset_closedBall ((half_lt_self rp).trans rd').le) le_rfl
      have V := jet.mono (closedBall_subset_closedBall ((half_lt_self rp).trans_le r₂).le) le_rfl
      rw [add_mul,mul_assoc (2^(n+1)*M) C₂ a]
      apply (f.add (dA.row V).neg).congr
      intro x hx
      filter_upwards [isOpen_ball.mem_nhds (inn hx)] with y hy
      have hy' := ball_subset_ball (l₁.trans (half_lt_self hd)).le hy
      have gy : ∀ᶠ z in 𝓝 y, LocalMetric.RegularAt (g (b,q)) z := by
        filter_upwards [isOpen_ball.mem_nhds hy'] with z hz
        exact h.regular hq hit hz
      have eq := rough_direction (f:=fun z => roughOne (g (b,q)) u z j) gy (reg y hy)
        ((A.diff y (ball_subset_closedBall hy')).differentiableAt one_ne_zero)
        (Eventually.of_forall fun _ => rfl) v
      rw [sub_eq_add_neg] at eq
      exact eq
    have inc := closedBall_subset_ball (x:=o q) (sr.trans_le r₁)
    constructor
    · apply Spatial.gain_one (k:=n+2) isOpen_ball
      · exact (sm.differentiableOn (by norm_num)).mono (ball_subset_ball (sr.trans_le r₁).le)
      exact fun v hv => (gain v hv).1
    rw [Control]
    refine ⟨jet.base.mono (closedBall_subset_closedBall (sr.trans_le r₂).le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ap.le),?_,?_⟩
    · intro x hx
      have hu := reg x (inc hx)
      have d := hu.fderiv_right (m:=2) (by norm_num)
      exact (hu.of_le (by norm_num)).prodMk
        ((d.of_le (by norm_num)).prodMk (d.fderiv_right (m:=1) (by norm_num)))
    intro v hv
    apply ((gain v hv).2.mono (Subset.refl _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ap.le)).congr
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (inc hx)] with y hy
    exact fullJet_direction (reg y hy) v

end Ricci5.Kummer.RealGeometry
