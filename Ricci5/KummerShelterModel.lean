import Ricci5.KummerShelterEncode
import Ricci5.KummerStillAffine

/-! # Cancellations on the unit transverse model away from the axis -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

theorem covers (h : Band v) (m : lead d q ≠ 0) :
    Ribbon.Covers (base 1) (Meridian.patch d) (fun z => encodeFlat d z.2) (v,q) := by
  have l : Continuous (lead d) := by cases d; exact continuous_fst; exact continuous_snd
  have e : ∀ᶠ z : Spin × C2 in 𝓝 (v,q), lead d z.2 ≠ 0 :=
    (l.continuousAt.comp continuousAt_snd).eventually_ne m
  refine Still.rigid (f:=encodeFlat d)
    (((encode_analytic _ m).restrict_scalars ℝ).of_le (by norm_num)) ?_ ?_
  · filter_upwards [e,continuousAt_fst.tendsto.eventually h.nearby] with z j r
    intro i a
    simp only [base,one_mul]
    exact tensor r j i a
  exact e.mono fun z j => fun w => velocity d z.1 w j

theorem model (h : Band v) (k : 0 < flatNorm q) :
    Still.Quiet (base 1) Canvas.frame v q := by
  obtain ⟨d,m⟩ : ∃ d, lead d q ≠ 0 := by
    by_cases r : q.1 = 0
    · refine ⟨true,?_⟩
      change q.2 ≠ 0
      intro j
      simp [flatNorm,r,j] at k
    exact ⟨false,r⟩
  exact (Still.affine h d _).pull (covers h m) (sound h k 1)
    (Meridian.patch_sound h _ _) (ContinuousLinearEquiv.refl ℝ C2) _

end Ricci5.Shelter
