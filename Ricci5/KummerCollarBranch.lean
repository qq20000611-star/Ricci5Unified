import Ricci5.KummerCollarBolt

/-! # The same smooth branch may be used on a neighborhood -/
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

open Kummer.EHBolt
variable {i d : Bool}

theorem branch {L : C2 → C2} (m : lead d (L p) ≠ 0)
    (e : encodeFlat d ∘ L =ᶠ[𝓝 p] id) (l : DifferentiableAt ℝ L p)
    (h : Band v) (S : ℝ) :
    cap S d v p = pull (metric S v (L p)) (fderiv ℝ L p) ∧
    capShift S d v p = (fderiv ℝ (encodeFlat d) (L p)).comp (liftMap S v (L p)) := by
  have r := match_of S h m (show encodeFlat d (L p) = p from e.self_of_nhds)
  have j := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (((encode_analytic d m).restrict_scalars ℝ).differentiableAt
    (by norm_num)) l,fderiv_id] at j
  have k (i : C2) : fderiv ℝ (encodeFlat d) (L p) (fderiv ℝ L p i) = i :=
    DFunLike.congr_fun j i
  refine ⟨?_,ContinuousLinearMap.ext r.velocity⟩
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  have q := r.tensor (fderiv ℝ L p a) (fderiv ℝ L p b)
  rw [k,k] at q
  exact q

theorem cap_symm (S : ℝ) (d : Bool) (v : Spin) (p : C2) : Symm (cap S d v p) := by
  by_cases m : p.2 = 0
  · rw [cap,ite_eq_left m]; exact affine_symm v p
  rw [cap,ite_eq_right m]
  exact fun i j => symmetric _ _ _ _ _

theorem cap_positive (S : ℝ) (d : Bool) (h : Band v) (p : C2) :
    Positive (cap S d v p) := by
  by_cases m : p.2 = 0
  · rw [cap,ite_eq_left m]; exact h.affine_positive p
  rw [cap,ite_eq_right m]
  intro i j
  apply positive h (show 0 < flatNorm (capLift d p.2 p) by
    rw [lift_norm d m m]; exact radiusSq_pos m) S (fderiv ℝ (capLift d p.2) p i)
  intro k
  apply j
  rw [←lift_inverse d m i,k,map_zero]

end Ricci5.Collar
