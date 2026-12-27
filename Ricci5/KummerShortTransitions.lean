import Ricci5.KummerUniformPatchComparison
import Ricci5.KummerPairTransport

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A sufficient geometric test for the remaining short pairs.
Only the coordinates of the two endpoints and the two normalized
linear functionals on the same solution chart are needed. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

/-- The two functionals and both points are chosen before the section.
The factors h and s are the test and solution radii, respectively. -/
def ShortTransitions (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν s θ H : ℝ) : Prop :=
  ∀ c h, 0 < h → h ≤ 1 → Admissible P h c → ∀ j, ∀ x ∈ closedBall (0:E) h,
    ∀ z ∈ closedBall (0:E) h, x ≠ z → ‖x-z‖ < θ*h →
    ∃ (y : Resolved) (v w : E) (L R : E →L[ℝ] ℝ),
      v ∈ closedBall (p y).center s ∧ w ∈ closedBall (p y).center s ∧
      ‖L‖ ≤ H ∧ h*‖L-R‖ ≤ H*‖x-z‖ ∧ h*‖v-w‖ ≤ H*s*‖x-z‖ ∧
      ∀ u : OneForm,
        rowWeight (-(ν+1)) h c * sourceValues P ν u c j x = L ((p y).read P (ν+2) u v) ∧
        rowWeight (-(ν+1)) h c * sourceValues P ν u c j z = R ((p y).read P (ν+2) u w)

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ ν α s θ H K : ℝ}

theorem ShortTransitions.near (a : ShortTransitions P p ν s θ H)
    (ha : 0 < α) (hb : α < 1) (hs : 0 < s) (ht : θ ≤ 1) (hH : 0 ≤ H) :
    NearComparison P p ν α s θ ((H*H^α+H)) := by
  intro B u hB b c r hr le ok j x hx z hz close
  by_cases eq : x = z
  · rw [eq,sub_self,abs_zero,mul_zero]
    positivity
  obtain ⟨y,v,w,L,R,hv,hw,hL,hR,coord,read⟩ := a c r hr le ok j x hx z hz eq close
  let f := (p y).read P (ν+2) u
  have atW : ‖f w‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hB).mpr fun k => (b y k).sup w hw
  have osc : s^α * ‖f v - f w‖ ≤ B * ‖v-w‖^α := by
    have pos := Real.rpow_pos_of_pos hs α
    rw [mul_comm,← le_div_iff₀ pos]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    exact (b y k).osc v hv w hw
  have est := transport_pair hs hr ha hb hH hB (norm_nonneg (x-z))
    (close.le.trans (mul_le_of_le_one_left hr.le ht)) hL hR coord atW osc
  obtain ⟨e,d⟩ := read u
  rw [← e,← d,← mul_sub,abs_mul,abs_of_pos (rowWeight_pos _ hr c),← mul_assoc,mul_comm (r^α)] at est
  exact est

theorem uniform_comparison_of_transitions (hd : 0 < δ) (lo : 0 < ν) (ha : 0 < α)
    (hb : α < 1) (ht : 0 < θ) (ht' : θ ≤ 1) (hk : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {s : ℝ}, P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      (∀ y (i j : I), |((p y).metric P (p y).center)⁻¹ i j| ≤ K) → 0 < s →
      ShortTransitions P p ν s θ H → PatchComparison P p ν α s C := by
  obtain ⟨D,pos,bound⟩ := uniform_patch_comparison hd lo ha.le ht hk
  exact ⟨max D (H*H^α+H),pos.trans_le (le_max_left _ _),fun small valid inv hs h =>
    bound small valid inv hs.le (h.near ha hb hs ht' hH)⟩

end Ricci5.Kummer.RealGeometry
