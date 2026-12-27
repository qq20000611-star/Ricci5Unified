import Ricci5.KummerCollarSwitch
import Ricci5.KummerAtlasTensors

/-! # Chartwise metric and horizontal velocity on the active cover -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

def vertical (S : ℝ) (v : Spin) : ChartIndex → C2 → Tensor
  | .cap _ d => cap S d v
  | .window _ => fun _ => euclid

def horizontalMap (S : ℝ) (v : Spin) : ChartIndex → C2 → Spin →L[ℝ] C2
  | .cap _ d => capShift S d v
  | .window _ => fun _ => 0

theorem vertical_sym (S : ℝ) (v : Spin) (i : ChartIndex) (x : C2) :
    Symm (vertical S v i x) := by
  cases i
  · exact euclid_symm
  · exact cap_symm _ _ _ _

theorem vertical_pos (h : Band v) (S : ℝ) (i : ChartIndex) (x : C2) :
    Positive (vertical S v i x) := by
  cases i
  · exact flat_positive
  · exact cap_positive _ _ h _

theorem on_exterior (s : 0 < S) (e : 2*S < (coreRadius/2)^2)
    (v : Spin) (i : ChartIndex) (p : i.domain) (m : i.param p ∈ exterior S) :
    (∀ j, vertical S v i p j j = i.flatEnergyAt p j) ∧ horizontalMap S v i p = 0 := by
  cases i with
  | window t => exact ⟨euclid_diag,rfl⟩
  | cap b d =>
    have l := exterior_cap_flat e b d p m
    have k : p.val.2 ≠ 0 := by
      intro a
      simp [radiusSq,a] at l
      linarith
    have n : 2*S ≤ flatNorm (capLift d p.val.2 p) := by rw [lift_norm d k k]; exact l.le
    obtain ⟨g,y⟩ := flat s n v
    simp only [vertical,horizontalMap,cap,capShift,ite_eq_right k,g,y]
    constructor
    · intro j
      change euclid (fderiv ℝ (capLift d p.val.2) p j) (fderiv ℝ (capLift d p.val.2) p j) = _
      rw [euclid_diag,((capLift_analytic d k).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
      exact (capLift_pullbacks d k).2 j
    · apply ContinuousLinearMap.ext
      intro w
      simp

end Ricci5.Collar
