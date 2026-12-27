import Ricci5.KummerCollarSmooth

/-! # Joint regularity through the exceptional set -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {f g : E → Spin} {A B : E → C2} {c : E → ℝ}
  {D : E → Spin →L[ℝ] Spin}

theorem cap_smooth (h : Band (f p₀)) (s : 0 < S) (a : ContDiffAt ℝ ∞ f p₀)
    (d : ContDiffAt ℝ ∞ A p₀) (i : Bool) :
    ContDiffAt ℝ ∞ (fun z => cap S i (f z) (A z)) p₀ ∧
    ContDiffAt ℝ ∞ (fun z => capShift S i (f z) (A z)) p₀ := by
  by_cases m : (A p₀).2 = 0
  · have j : radiusSq (A p₀) = 0 := by simp [radiusSq,m]
    have e : ContinuousAt (fun y => radiusSq (A y)) p₀ := radiusSq_continuous.continuousAt.comp
      d.continuousAt
    have l : ContinuousAt (fun y => 64 * scale (f y)) p₀ :=
      continuousAt_const.mul (h.smooth.continuousAt.comp a.continuousAt)
    have b : ∀ᶠ y in 𝓝 p₀, cap S i (f y) (A y) = affine (f y) (A y) ∧
        capShift S i (f y) (A y) = innerMap' i (f y) (A y) := by
      filter_upwards [a.continuousAt.eventually h.nearby,e.eventually (gt_mem_nhds (j.trans_lt s)),
        e.eventually_lt l (j.trans_lt (mul_pos (by norm_num) h.scale_pos))] with y k r u
      exact near_bolt k s (le_of_lt r) u i
    obtain ⟨g,k⟩ := bolt_smooth h a d i
    exact ⟨g.congr_of_eventuallyEq (b.mono fun _ w => w.1),
      k.congr_of_eventuallyEq (b.mono fun _ w => w.2)⟩
  exact regular_smooth h m a d S i

end Ricci5.Collar
