import Ricci5.KummerOrbitModeGrid

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instGridJetTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set Labels} {f : Labels → E} {u : Labels} {K : ℝ}

theorem ModeIncrement.smooth (w : ModeIncrement) (op : IsOpen S)
    (h : ContDiffOn ℝ ∞ f S) : ContDiffOn ℝ ∞ (w.diff f) (w.domain S) := by
  intro x hx
  have m : ContDiffAt ℝ ∞ w.move x := contDiffAt_id.add contDiffAt_const
  exact ((((h.contDiffAt (op.mem_nhds hx.2)).comp x m).sub
    (h.contDiffAt (op.mem_nhds hx.1))).const_smul w.t⁻¹).contDiffWithinAt

theorem ModeIncrement.jet (w : ModeIncrement) (op : IsOpen S)
    (h : ContDiffOn ℝ ∞ f S) (l : List Labels) :
    EqOn (labelJet l (w.diff f)) (w.diff (labelJet l f)) (w.domain S) := by
  induction l with
  | nil => intro x hx; rfl
  | cons p l ih =>
    intro x hx
    have d (z) (hz : z ∈ S) := ((labelJet_smooth l (h.contDiffAt (op.mem_nhds hz))).differentiableAt
      (by simp)).hasFDerivAt
    have m : HasFDerivAt w.move (ContinuousLinearMap.id ℝ Labels) x :=
      (hasFDerivAt_id x).add_const (w.t • w.v)
    have a := ((((d _ hx.2).comp x m).sub (d _ hx.1)).const_smul w.t⁻¹)
    have b := a.congr_of_eventuallyEq (ih.eventuallyEq_of_mem ((w.open_domain op).mem_nhds hx))
    exact DFunLike.congr_fun b.fderiv p

theorem modeDelta_bound (op : IsOpen S) (cv : Convex ℝ S)
    (h : ContDiffOn ℝ ∞ f S) (kp : 0 ≤ K) {l : List ModeIncrement}
    (grid : ModeGrid S l u)
    (bd : ∀ x ∈ S, ∀ t, ShortLabels t → t.length = l.length → ‖labelJet t f x‖ ≤ K) :
    ‖modeDelta l f u‖ ≤ K := by
  induction l generalizing S f with
  | nil => exact bd u grid.base [] (by simp [ShortLabels]) rfl
  | cons w l ih =>
    apply ih (w.open_domain op) (w.convex_domain cv) (w.smooth op h) grid
    intro x hx t ht tl
    rw [w.jet op h t hx,ModeIncrement.diff,norm_smul]
    have d (z) (hz : z ∈ S) : DifferentiableAt ℝ (labelJet t f) z :=
      (labelJet_smooth t (h.contDiffAt (op.mem_nhds hz))).differentiableAt (by simp)
    have b (z) (hz : z ∈ S) : ‖fderiv ℝ (labelJet t f) z‖ ≤ K := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm kp
      intro v hv
      apply bd z hz (v::t) _ (by simp [tl])
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hv.le
      · exact ht _ ha
    have k := cv.norm_image_sub_le_of_norm_fderiv_le d b hx.1 (show w.move x ∈ S from hx.2)
    apply (mul_le_mul_of_nonneg_left k (norm_nonneg _)).trans
    rw [ModeIncrement.move,add_sub_cancel_left,norm_smul,norm_inv]
    by_cases e : w.t = 0
    · simpa [e] using kp
    rw [mul_left_comm,←mul_assoc ‖w.t‖⁻¹,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e),one_mul]
    exact mul_le_of_le_one_right kp w.small


/-- An order-n difference bound passes to each ordered parameter derivative,
without changing its constant. Only grids based at the point are needed. -/
theorem modeDelta_jet (op : IsOpen S) (h : ContDiffOn ℝ ∞ f S)
    (hu : u ∈ S) {l : List Labels} (short : ShortLabels l)
    (bd : ∀ t, ModeGrid S t u → t.length = l.length → ‖modeDelta t f u‖ ≤ K) :
    ‖labelJet l f u‖ ≤ K := by
  induction l generalizing S f with
  | nil => exact bd [] hu rfl
  | cons p l ih =>
    have hp := short p (by simp)
    have hl : ShortLabels l := fun a ha => short a (List.mem_cons_of_mem _ ha)
    have d := (labelJet_smooth l (h.contDiffAt (op.mem_nhds hu))).differentiableAt (by simp)
    have cv : Tendsto (fun t : ℝ => t⁻¹ • (labelJet l f (u+t • p)-labelJet l f u)) stepFilter
        (𝓝 (labelJet (p::l) f u)) :=
      hasLineDerivAt_iff_tendsto_slope_zero.mp (d.hasFDerivAt.hasLineDerivAt p)
    have m : Tendsto (fun t : ℝ => u+t • p) stepFilter (𝓝 u) := by
      simpa using (tendsto_const_nhds (x:=u)).add
        ((tendsto_id (x:=stepFilter)).mono_right nhdsWithin_le_nhds |>.smul_const p)
    apply le_of_tendsto cv.norm
    filter_upwards [m (op.mem_nhds hu)] with t ht
    let w : ModeIncrement := ⟨p,hp,t⟩
    have g : u ∈ w.domain S := ⟨hu,ht⟩
    have a := ih (w.open_domain op) (w.smooth op h) g hl (fun r hr rl =>
      bd (w::r) hr (by simp [rl]))
    rwa [w.jet op h l g] at a

end Ricci5.Kummer.Forms.IndependentMarking
