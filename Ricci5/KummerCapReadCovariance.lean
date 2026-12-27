import Ricci5.KummerCapReadParity

/-! # The real-space cap reading intertwines the full finite symmetry group -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {f : ι → Field}
  {A : Form C2} {M : ℝ}

variable [FlatShape] {H : ι → View} {D : ι → Data} {U : Tensor}
  {W : ι → Tensor} {F : View} {R : Data}

open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
variable {P₀ : BaseMetric.Path}

theorem covariance (fit : Collar.Fits S) (h : Transverse.Thin T α P₀)
    (g : G) (b : Tip) (U : Tensor) (t : ℝ) (x : Circle) :
    moment P₀ T S (act g U) b t x =
      moment P₀ T S U (g.toAdd.1+b) t (mirror g x) := by
  obtain ⟨r,rfl⟩ : ∃ r, Circle.exp r = x := ⟨_,Circle.exp_arg _⟩
  by_cases k : g.toAdd.2 = 0
  · have e : field S b (act g U) = field S (g.toAdd.1+b) U := by
      funext u v
      rw [action fit,angle,ite_eq_left k]
      rfl
    simp only [moment,atLift,e,mirror,k,ite_true]
  rw [mirror,ite_eq_right k,← Circle.exp_neg,moment_exp fit,moment_exp fit]
  have d (t r : ℝ) : area P₀ t (-r) = area P₀ t r := by
    rw [area,area,Circle.exp_neg,h.even]
  have e : (fun t => area P₀ t r) = fun t => area P₀ t (-r) := funext fun t => (d t r).symm
  obtain ⟨e₁,e₂⟩ := parity (d t) r
  have c : P₀ t (Circle.exp r) = P₀ t (Circle.exp (-r)) := by rw [Circle.exp_neg,h.even]
  unfold atLift
  rw [action fit,reflect fit _ _ _ _ _ k,angle,ite_eq_right k,ContinuousLinearEquiv.neg_apply]
  rw [e₁,e₂,e,c,drift_neg (h.band _ _)]

end Ricci5.CapRead
