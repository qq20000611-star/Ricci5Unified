import Ricci5.KummerB2RadiusCompare
import Ricci5.KummerB2SiteLength
import Ricci5.KummerB2Models

/-! # Uniform comparison on the actual resolution -/
noncomputable section
open Filter Topology Set Matrix
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open RealGeometry
open Schauder.SecondOrder.Change
open Concentration.Physical (rough_smul)
open Metric (ball)
local notation "∞" => (⊤ : ℕ∞)
variable [FlatShape] {Ω ι : Type*}
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical
variable {ref : Metric}

open Metric (closedBall closedBall_subset_ball)

namespace MetricAtlas
variable {a : MetricAtlas Ω ι ref} {regions : ∀ w, Regions (a.P w)}

/-- Only a comparison of radii is required. The radius used by the
three limiting models is the fourth root of a⁴+r⁴ near a tip. -/
def Aligned (a : MetricAtlas Ω ι ref) (regions : ∀ w, Regions (a.P w)) :=
  ∀ r ∈ Ioo (0:ℝ) a.R, ∃ L ≥ 1,
  ∀ w i x, x ∈ closedBall (0:X) r →
    let t := (fourth (regions w).scale.a (a.chart w i x))^((1:ℝ)/4)
    a.s w i ≤ L*t ∧ t ≤ L*a.s w i

theorem entries (a : MetricAtlas Ω ι ref) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) a.R) :
    ∃ K ≥ 1, ∀ w i x, x ∈ closedBall (0:X) r →
      (∀ j, |a.G w i x j j| ≤ K) ∧ (∀ j k, |(a.G w i x)⁻¹ j k| ≤ K) := by
  obtain ⟨A,_,h⟩ := Val.finite (F := fun j (w : Ω × ι) x => a.G w.1 w.2 x j j)
    (fun j => (a.metric.entries j j).val) hr
  obtain ⟨B,_,g⟩ := Val.finite (F := fun jk : IX × IX => fun (w : Ω × ι) x => (a.G w.1 w.2 x)⁻¹ jk.1 jk.2)
    (fun jk => (a.metric.inverse jk.1 jk.2).val) hr
  exact ⟨max 1 (max A B),le_max_left _ _,fun w i x hx =>
    ⟨fun j => (h j (w,i) x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
     fun j k => (g (j,k) (w,i) x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem comparison (h : a.Aligned regions) (δ r : ℝ) (hr : r ∈ Ioo (0:ℝ) a.R) :
    ∃ C ≥ 0, ∀ w i v x, x ∈ closedBall (0:X) r →
      let P := (regions w).scale
      let z := Physical.size P δ (energy (a.P w)) (form ref v) (a.chart w i x)
      ‖a.atlas.W δ w i v x‖ ≤ C*z ∧ z ≤ C*‖a.atlas.W δ w i v x‖ := by
  obtain ⟨L,l,g⟩ := h r hr
  obtain ⟨K,k,d⟩ := a.entries hr
  have lp := zero_lt_one.trans_le l
  have kp := zero_lt_one.trans_le k
  refine ⟨4*K*L^|δ|,by positivity,?_⟩
  intro w i v x hx
  let t := (fourth (regions w).scale.a (a.chart w i x))^((1:ℝ)/4)
  have tp : 0 < t := Real.rpow_pos_of_pos (fourth_pos (regions w).scale.ha _) _
  have sp := a.radius w i
  have p : fourth (regions w).scale.a (a.chart w i x) ^ (δ/4) = t^δ := by
    unfold t
    rw [← Real.rpow_mul (fourth_pos (regions w).scale.ha _).le]
    ring_nf
  have op := closedBall_subset_ball hr.2 hx
  obtain ⟨v₀,v₁⟩ := d w i x hx
  obtain ⟨st,ts⟩ := g w i x hx
  have x₁ := length_lower (a.metric.positive (w,i) _ op) k v₀ (a.read w i v x)
  have x₂ := length_upper k v₁ (a.read w i v x)
  have n := dual_length_nn (a.G w i x) (a.read w i v x)
  have e : ‖a.atlas.W δ w i v x‖ = (a.s w i)^δ * ‖a.read w i v x‖ := by
    change ‖(a.s w i)^δ • a.read w i v x‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos sp δ)]
  dsimp only [Physical.size]
  rw [e,p,a.length w i v x op]
  constructor
  · have b := mul_le_mul (powers_le sp tp l st ts δ) x₁ (norm_nonneg _) (by positivity)
    apply b.trans
    have le := mul_nonneg (show 0 ≤ L^|δ| * t^δ by positivity) (mul_nonneg kp.le n)
    nlinarith only [le]
  · exact (mul_le_mul (powers_le tp sp l ts st δ) x₂ n (by positivity)).trans_eq (by ring)

end MetricAtlas

end Ricci5.Kummer.AxialGauge.Intrinsic

