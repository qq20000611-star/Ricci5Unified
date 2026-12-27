import Ricci5.KummerFluxRadius

/-! # The requested chart weight is bounded by any enclosing radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ALE (Spin)
open ProductAtlas
open AxialFamily (patch fits)
open BaseMetric (height lateral Good)
variable [FlatShape] {v : Spin} {x y : C2} {r s : ℝ} {P : FiveManifold}
  {A : Site} {b : Tip} {d : Bool}

def Encloses (P : Resolved) (r : ℝ) :=
  coreRadius^2 ≤ r ∨ ∃ b d, ∃ p : affineDomain, P = chartParam b d p ∧ radiusSq p.val ≤ r

theorem Encloses.normal (m : Encloses P.1 r) (h : P.1 ∈ exterior patch) :
    2*patch ≤ r := by
  rcases m with e|⟨b,d,p,e,y⟩
  · exact (fits.fit.trans half_core_sq).le.trans e
  exact (exterior_cap_flat fits.fit b d p (e ▸ h)).le.trans y

theorem Encloses.cap {b : Tip} {d : Bool} {p : affineDomain}
    (m : Encloses (chartParam b d p) r) : radiusSq p.val ≤ r := by
  rcases m with e|⟨c,f,q,e,y⟩
  · exact (show radiusSq p.val < coreRadius^2 from p.property).le.trans e
  rwa [radius_agrees b c d f p q e]

theorem Encloses.weight (m : Encloses P.1 r) (h : Mark.Band v) (k : Good patch A P) :
    Covering.weight A.index v (lateral (A.chart P)) ≤ Mark.scale v + charge * Real.sqrt r := by
  obtain ⟨q,e,t⟩ := coordinates k
  rw [←e]
  have u := k.2
  generalize A.index = i at q t u ⊢
  cases i with
  | window =>
    exact (pays (m.normal u)).trans (le_add_of_nonneg_left h.scale_pos.le)
  | cap b d =>
    change Mark.scale v + Barrier.root (fibreSquare q.val) ≤ _
    rw [currency]
    exact add_le_add_right ((Real.sqrt_le_sqrt (Encloses.cap (p:=q) (b:=b) (d:=d)
      (by rw [show chartParam b d q = P.1 from t]; exact m))).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg r) charge_ge)) _

end Ricci5.Flux
