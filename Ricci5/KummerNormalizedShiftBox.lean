import Ricci5.KummerPeriodShiftBound
import Ricci5.KummerNormalizedShift
import Ricci5.KummerScalarProductBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The full spatial Hölder estimates for derivatives of the raised
field also hold for an arbitrary positive spatially constant metric
normalization. Only the derivatives of its reciprocal enter the bound. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder GaugeWeight

theorem normalized_shift_bound {ν α δ : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) (C H : ℕ → ℝ) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {U : Set ℝ} {w : ℝ → WeightedC2 P p ν α δ} {c : ℝ → ℝ},
      SmallScale P r → (∀ y, (p y).valid P y δ) → IsOpen U →
      ContDiffOn ℝ (⊤ : ℕ∞) w U → ContDiffOn ℝ (⊤ : ℕ∞) (fun t => (c t)⁻¹) U →
      (∀ t ∈ U, 0 < c t) → MapsTo areaCoordinate U (ball (1:ℝ) (1/2)) →
      (∀ n t, t ∈ U → ‖iteratedDeriv n w t‖ ≤ C n * P.a^(ν+1)) →
      (∀ n t, t ∈ U → ‖iteratedDeriv n (fun b => (c b)⁻¹) t‖ ≤ H n) →
      ∀ u ∈ U, u ∈ ball (0:ℝ) ρ → ∀ n y s, 0 < s → s < δ →
        OnBall (fun x => iteratedDeriv n (fun t => normalizedShift c t (w t) y x) u)
          (p y).center s α (D n * (P.a / radiusAt P.a y)^(ν+1)) := by
  obtain ⟨r,ρ,D,hr,hρ,pos,bound⟩ := period_shift_bound lo ha hb hd le (scalarProductCost H C)
  refine ⟨min r capScaleThreshold,ρ,D,lt_min hr capScaleThreshold_pos,hρ,pos,?_⟩
  intro P p U w c sm valid hU hw hc hp map bw bc u hu hit n y s hs sub
  have sr : SmallScale P r := ⟨(lt_min_iff.mp sm.1).1,
    (lt_min_iff.mp sm.2.1).1,(lt_min_iff.mp sm.2.2).1⟩
  have sc : SmallScale P capScaleThreshold := ⟨(lt_min_iff.mp sm.1).2,
    (lt_min_iff.mp sm.2.1).2,(lt_min_iff.mp sm.2.2).2⟩
  let v := fun t => (c t)⁻¹ • w t
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) v U := hc.smul hw
  have bv (k : ℕ) : ‖iteratedDeriv k v u‖ ≤ scalarProductCost H C k * P.a^(ν+1) :=
    scalar_product_bound hU hc hw bc bw k u hu
  apply (bound sr valid hU hv u hu hit bv n y s hs sub).of_germs
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball sub hx)] with z hz
  have eq : (fun t => normalizedShift c t (w t) y z) =ᶠ[𝓝 u]
      (fun t => areaShift (areaCoordinate t) (v t) y z) := by
    filter_upwards [hU.mem_nhds hu] with t ht
    have e := normalized_shift_eq (c:=c) sc valid le (map ht) (hp t ht) (v t) y z hz
    simpa only [v,smul_inv_smul₀ (hp t ht).ne'] using e
  exact (eq.iteratedDeriv n).self_of_nhds

end Ricci5.Kummer.RealGeometry
