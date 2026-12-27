import Ricci5.KummerB1InputTensor

/-! Pointwise weighted control, retaining the sharper decay at the other fifteen tips. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
open PeriodChart
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Length

variable [FlatShape] {c C : ℝ} {d : ModeConstants c C}
    {φ : Labels → Labels} {U : Set Labels} {M : ℕ → ℝ} {u p : Labels}
    {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R}

theorem inputJet_bound (d : ModeConstants c C) (M : ℕ → ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ U}, Substitution φ U d.ball M →
      ∀ i : ModeChart d, ∀ u ∈ U, ∀ x ∈ Metric.ball (0:C2) (1/4),
      ∀ l : List Labels, ShortLabels l → l.length = n → ‖inputJet φ i l u x‖ ≤ K * i.weight := by
  choose B _ b using d.tensorJet_bound
  refine ⟨frechetCompCost M B n,(frechetCompCost_pos _ _ _).le,?_⟩
  intro φ U h i u hu x hx l sh len
  let f := fun v => i.tensor v x
  have sm : ContDiffAt ℝ ∞ f (φ u) :=
    (i.tensor_regular _ (h.maps hu) x (modeDisk_sub (ball_subset_closedBall hx))).comp
      (f:=fun v : Labels => (v,x)) _ (contDiffAt_id.prodMk contDiffAt_const)
  have bd (m) : ‖iteratedFDeriv ℝ m f (φ u)‖ ≤ B m * i.weight :=
    grid_frechet_bound sm (b m i _ (h.maps hu) _ hx)
  apply (grid_label_bound (sm.comp u (h.smooth u hu)) sh).trans
  rw [len]
  exact h.weighted hu sm i.weight_pos.le bd n

theorem inputSquare_bound (a : ModeConstants c C) (M : ℕ → ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ U}, Substitution φ U a.ball M →
      ∀ i : ModeChart a, ∀ u ∈ U, ∀ x ∈ Metric.ball (0:C2) (1/4),
      ∀ l : List Labels, ShortLabels l → l.length = n → ∀ j : Fin 3,
        tailSquare (i.frame (φ u) x) (inputJet φ i l u x) j ≤ K * i.weight^2 := by
  obtain ⟨D,d,hd⟩ := tailEval_bound (a.H 0 0)
  obtain ⟨H,_,hh⟩ := inputJet_bound a M n
  refine ⟨16*(D*H)^2,by positivity,?_⟩
  intro φ U h i u hu x hx l sh len j
  let B := i.frame (φ u) x
  let T := inputJet φ i l u x
  have b (q k : Fin 4) : (tailEval j (tailAxes B q) (tailAxes B k) T)^2 ≤ (D*(H*i.weight))^2 := by
    rw [←sq_abs,←Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (((tailEval j (tailAxes B q) (tailAxes B k)).le_opNorm T).trans
      (mul_le_mul (hd B (i.frame_mem (h.maps hu) hx) j q k) (hh h i u hu x hx l sh len) (norm_nonneg _) d)) 2
  calc
    _ ≤ ∑ _q : Fin 4, ∑ _k : Fin 4, (D*(H*i.weight))^2 :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ => b q k
    _ = _ := by simp; ring

theorem inputWeighted_bound (a : ModeConstants c C) (M : ℕ → ℝ) (n : ℕ) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
    ∀ {φ U}, Substitution φ U a.ball M →
    ∀ {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {p u : Labels},
      ControlledModes a p s → R^8 ≤ 1 → u ∈ U →
      ∀ (b : Tip) (j : Fin 3) (l : List Labels), ShortLabels l → l.length = n →
      ∀ E : TangentBases, (s (φ u)).orthonormal E → ∀ r : ℝ, ∀ y ∈ tipTail b r,
        weightedLabelSquare (s ∘ φ) b j l u E y ≤ B * (R^8)^4 * tailEnvelope L (R^8) r y := by
  obtain ⟨B,bp,bd⟩ := inputSquare_bound a M n
  obtain ⟨L,lp,bw⟩ := tailEnvelope_bound (relativeFloor c) (shiftFactor c C)
  refine ⟨B,L,bp,lp,?_⟩
  intro φ U sub P R s p u h hr hu b j l sh len E he r y hy
  obtain ⟨z,za,hp,zy,w,act⟩ := h.cover y
  let i : ModeChart a := ⟨P,R,s,z,b,h.estimates z za hp w act⟩
  have cen := z.center_site
  rw [zy] at cen
  have hz : (0:C2) ∈ Metric.ball (0:C2) (1/4) := mem_ball_self (by norm_num)
  have e : labelSquare (s ∘ φ) b j l u y (E y) ≤ B * normalWeight z b ^ 2 :=
    (sub.square_eq i hu hz cen.1 (modeContraction_zero.trans cen.2.symm) l j (he y)).trans_le
      (bd sub i u hu 0 hz l sh len j)
  have wt := bw z (za.trans_le hr) b r (zy.symm ▸ hy)
  rw [za,zy] at wt
  unfold weightedLabelSquare
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans
  rw [mul_left_comm, mul_assoc B]
  exact mul_le_mul_of_nonneg_left wt bp


end Length
end Ricci5.Kummer.Forms.IndependentMarking
