import Ricci5.KummerMixedProduct
import Ricci5.KummerHigherSpatialGain
import Ricci5.KummerShiftRecursion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Mixed interior estimates for a solution valued in a fixed normed
space. Only its second jet has to be a bounded linear reading. No
higher-order boundedness of the reading is assumed. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Spatial
open LocalMetric.ShiftedSlice (roughOne)
local notation "∞" => (⊤ : ℕ∞)
set_option synthInstance.maxSize 8192
local instance mixJet1 : NormedAddCommGroup FullJet := inferInstance
local instance mixJet2 : NormedSpace ℝ FullJet := inferInstance
local instance mixJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance mixJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def jetFamily (R : W → E → E) (w : X → W) (x : E) (p : X) := fullJet (R (w p)) x

structure JetReading (R : W → E → E) (o : E) (δ α : ℝ) : Prop where
  initial : ∀ v, OnBall (R v) o (δ/2) α ‖v‖
  linear : ∀ x ∈ ball o δ, ∃ L : W →L[ℝ] FullJet, ∀ v, fullJet (R v) x = L v

variable {R : W → E → E} {o : E} {δ α : ℝ} {w : X → W} {u : X}

theorem JetReading.shrink (h : JetReading R o δ α) {s : ℝ} (le : s ≤ δ) :
    JetReading R o s α :=
  ⟨fun v => (h.initial v).mono (closedBall_subset_closedBall (by linarith)) le_rfl,
    fun x hx => h.linear x (ball_subset_ball le hx)⟩

theorem JetReading.smooth (h : JetReading R o δ α) (hw : ContDiffAt ℝ ∞ w u)
    {s : ℝ} (lt : s < δ) : ParamSmooth (closedBall o s) u (jetFamily R w) := by
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball lt hx)] with y hy
  obtain ⟨L,eq⟩ := h.linear y hy
  have e : jetFamily R w y = L ∘ w := funext fun p => eq (w p)
  rw [e]
  exact L.contDiff.contDiffAt.comp u hw

theorem JetReading.deriv (h : JetReading R o δ α) (hw : ContDiffAt ℝ ∞ w u)
    (d : X) {x : E} (hx : x ∈ ball o δ) :
    jetFamily R (fun p => fderiv ℝ w p d) x =ᶠ[𝓝 u] pd d (jetFamily R w) x := by
  obtain ⟨L,eq⟩ := h.linear x hx
  have e : jetFamily R w x = L ∘ w := funext fun p => eq (w p)
  filter_upwards [(hw.of_le (m:=1) (by simp)).eventually (by simp)] with p hp
  unfold pd
  rw [e,(L.hasFDerivAt.comp p (hp.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  exact eq _

set_option maxHeartbeats 4800000 in
theorem SmoothMetricBox.mixed_gain {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set Z} {c : Z → E} {t ρ : ℝ} {g : (ℝ × Z) → MetricField}
    (h : SmoothMetricBox S c t ρ δ g) (hd : 0 < δ) (le : δ ≤ 1/2)
    (ha : 0 < α) (hb : α < 1) (B : ℕ → ℝ) (J M : ℝ) (k n : ℕ) :
    ∃ s C : ℝ, 0 < s ∧ s < δ/2 ∧ 0 < C ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ,
      ∀ (a : ℝ), 0 < a →
      ∀ {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup W] [NormedSpace ℝ W] (R : W → E → E),
      JetReading R (c q) δ α → ∀ (w : X → W) (u : X), ContDiffAt ℝ ∞ w u →
      (∀ i, ‖iteratedFDeriv ℝ i w u‖ ≤ B i * a) →
      ∀ A : I → E → X → FullJet →L[ℝ] ℝ,
      (∀ j, ∀ x ∈ ball (c q) δ, A j x u = roughCLM (g (b,q)) 1 j x) →
      (∀ j, Mixed (closedBall (c q) (δ/2)) α k u n (A j) M) →
      (∀ j, Mixed (closedBall (c q) (δ/2)) α k u n
        (fun x p => A j x p (jetFamily R w x p)) (J*a)) →
      Mixed (closedBall (c q) s) α k u n (jetFamily R w) (C*a) := by
  induction n generalizing δ B J with
  | zero =>
    obtain ⟨s,C,sp,ls,cp,gain⟩ := h.higher_spatial_gain hd le ha hb (B 0) J k
    refine ⟨s,C,sp,ls,cp,?_⟩
    intro q hq b hit a ap X W _ _ _ _ R read w u hw bound A eq _ rhs
    refine ⟨read.smooth hw (ls.trans (half_lt_self hd)),?_⟩
    have init := (read.initial (w u)).mono (Subset.refl _) (show ‖w u‖ ≤ B 0 * a by
      simpa only [norm_iteratedFDeriv_zero] using bound 0)
    refine (gain q hq b hit a ap _ init ?_).2
    intro j
    apply (rhs j).base.congr
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx),
      (init.reg x hx).eventually (by norm_num)] with y hy ry
    simp only [eq j y hy,jetFamily,roughCLM_apply (h.regular hq hit hy) ry,one_mul]
  | succ m ih =>
    obtain ⟨r,D,rp,lr,dp,first⟩ := ih h hd le B J
    have rd := lr.trans (half_lt_self hd)
    obtain ⟨s,C,sp,ls,cp,next⟩ := ih (h.shrink_space rd.le) rp (rd.le.trans le)
      (fun i => B (i+1)) (J + 2^m*(2^(k+1)*M*D))
    refine ⟨s,max D C,sp,ls.trans (by linarith),dp.trans_le (le_max_left _ _),?_⟩
    intro q hq b hit a ap X W _ _ _ _ R read w u hw bound A eq coeff rhs
    have V := first q hq b hit a ap R read w u hw bound A eq
      (fun j => (coeff j).drop) (fun j => (rhs j).drop)
    have sr := ls.trans (half_lt_self rp)
    have sub := closedBall_subset_closedBall (x:=c q) (show r/2 ≤ δ/2 by linarith)
    refine ⟨read.smooth hw (sr.trans rd),V.base.mono (closedBall_subset_closedBall sr.le)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ap.le),?_⟩
    intro d small
    obtain ⟨smooth,est⟩ := direction_contraction_jets small hw
    have force (j : I) : Mixed (closedBall (c q) (r/2)) α k u m
        (fun x p => A j x p (jetFamily R (fun z => fderiv ℝ w z d) x p))
        ((J+2^m*(2^(k+1)*M*D))*a) := by
      have F := ((rhs j).mono sub le_rfl).row_deriv ((coeff j).mono sub le_rfl)
        (V.mono (closedBall_subset_closedBall (half_lt_self rp).le) le_rfl) small
      rw [add_mul,mul_assoc (2^m) _ a,mul_assoc (2^(k+1)*M) D a]
      apply F.congr
      intro x hx
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball
        ((half_lt_self rp).trans rd) hx)] with y hy
      filter_upwards [read.deriv hw d hy] with p hp
      exact congrArg (A j y p) hp
    have st := next q hq b hit a ap R (read.shrink rd.le) _ u smooth
      (fun i => (est i).trans (bound (i+1))) A
      (fun j x hx => eq j x (ball_subset_ball rd.le hx))
      (fun j => (coeff j).drop.mono sub le_rfl) force
    apply (st.mono (Subset.refl _) (mul_le_mul_of_nonneg_right (le_max_right _ _) ap.le)).congr
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (sr.trans rd) hx)] with y hy
    exact (read.deriv hw d hy).symm

end Ricci5.Kummer.RealGeometry
