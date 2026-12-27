import Ricci5.KummerOppositeBounds
import Ricci5.KummerOppositeRead
import Ricci5.KummerCoreCenter
import Ricci5.KummerRegularPair

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! For a core test and a solution patch on opposite affine sides,
both physical endpoints lie in the overlap. The pole is excluded
uniformly before either covector functional is selected. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine

private theorem opposite_pair {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {y : Resolved} {b : Tip} {i k : Bool} {a : C2} {h s C M : ℝ} {x z : E}
    (hh : 0 < h) (hs : 0 < s) (hc : 0 < C) (hm : 0 < M)
    (ad : Admissible P h (.core b i a))
    (hx : x ∈ closedBall (0:E) h) (hz : z ∈ closedBall (0:E) h)
    (near : ‖x-z‖ < s/M * h) (ne : k ≠ i)
    (nx : (CenteredCap.location a x).1 ≠ 0) (nz : (CenteredCap.location a z).1 ≠ 0)
    (patch : p y = .cap b k (affineChange (CenteredCap.location a x)))
    (bd : ‖oppositeDual a x‖ ≤ M)
    (diff : h*‖oppositeDual a x - oppositeDual a z‖ ≤ M*‖x-z‖)
    (move : h*‖coord (affineChange (CenteredCap.location a x)) -
      coord (affineChange (CenteredCap.location a z))‖ ≤ M*‖x-z‖)
    (rows : ∀ (D F : C2 →L[ℂ] C2) (j : I), ‖oppositeRow D j‖ ≤ C * ‖D‖ ∧
      ‖oppositeRow D j - oppositeRow F j‖ ≤ C * ‖D - F‖)
    (ν : ℝ) (j : I) :
    ReadsPair P p ν s (max (C*M) (M/s)) (.core b i a) h j x z := by
  let q := affineChange (CenteredCap.location a x)
  let w := affineChange (CenteredCap.location a z)
  have center : (p y).center = coord q := by rw [patch]; rfl
  have mem : ‖coord q - coord w‖ ≤ s := by
    apply le_of_mul_le_mul_left _ hh
    apply move.trans
    apply (mul_le_mul_of_nonneg_left near.le hm.le).trans_eq
    rw [← mul_assoc,mul_div_cancel₀ _ hm.ne',mul_comm]
  have dom (v : E) (hv : v ∈ closedBall (0:E) h) :
      CapHodgeScale.linear P.a (CenteredCap.location a v) ∈ affineDomain := by
    obtain ⟨_,f,_,eq,_⟩ := core_center ad hv
    exact eq.symm ▸ f.property
  obtain ⟨bound,change⟩ := rows (oppositeDual a x) (oppositeDual a z) j
  refine ⟨y,coord q,coord w,oppositeRow (oppositeDual a x) j,oppositeRow (oppositeDual a z) j,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [center]; exact mem_closedBall_self hs.le
  · rw [center,mem_closedBall,dist_comm,dist_eq_norm]; exact mem
  · exact bound.trans ((mul_le_mul_of_nonneg_left bd hc.le).trans (le_max_left _ _))
  · apply (mul_le_mul_of_nonneg_left change hh.le).trans
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left diff hc.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact move.trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hs).mp (le_max_right _ _)) (norm_nonneg _))
  · intro u
    rw [rowWeight,one_mul,one_mul,patch]
    exact ⟨opposite_read ne nx (dom x hx) q (ν+2) u j,
      opposite_read ne nz (dom z hz) q (ν+2) u j⟩

theorem opposite_side_transitions {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s) :
    ∃ θ H : ℝ, 0 < θ ∧ 0 < H ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {y : Resolved} {b : Tip} {i k : Bool} {a : C2} {h : ℝ} {x z : E},
    (p y).valid P y δ → 0 < h → h ≤ 1 → Admissible P h (.core b i a) →
    x ∈ closedBall (0:E) h → z ∈ closedBall (0:E) h → ‖x-z‖ < θ*h →
    k ≠ i → (CenteredCap.location a x).1 ≠ 0 →
    p y = .cap b k (affineChange (CenteredCap.location a x)) →
    ∀ (ν : ℝ) (j : I), ReadsPair P p ν s H (.core b i a) h j x z := by
  obtain ⟨t,M,ht,hm,control⟩ := opposite_bounds hd
  obtain ⟨C,hc,rows⟩ := oppositeRow_bound
  refine ⟨min t (s/M),max (C*M) (M/s),lt_min ht (div_pos hs hm),
    (mul_pos hc hm).trans_le (le_max_left _ _),?_⟩
  intro P p y b i k a h x z valid hh one ad hx hz close ne nx patch ν j
  have center : (p y).center = coord (affineChange (CenteredCap.location a x)) := by
    rw [patch]; rfl
  obtain ⟨nz,bd,diff,move⟩ := control hh one ad.2.1 hx nx (center ▸ valid.2.1)
    (close.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le))
  exact opposite_pair hh hs hc hm ad hx hz
    (close.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le))
    ne nx nz patch bd diff move rows ν j

end Ricci5.Kummer.RealGeometry

