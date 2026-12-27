import Ricci5.KummerCollarJoint

/-! # The affine switching function in both exterior encodings -/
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

omit [FlatShape] in
theorem lead_other (k : (encodeFlat d x).1 ≠ 0) : lead (!d) x ≠ 0 := by
  cases d <;> simp [encodeFlat,lead,other] at k ⊢ <;> tauto

omit [FlatShape] in
theorem encode_swap (h : lead d x ≠ 0) (k : (encodeFlat d x).1 ≠ 0) :
    encodeFlat (!d) x = affineChange (encodeFlat d x) := by
  have l := lead_other k
  cases d <;> simp [lead] at h l <;>
    simp [encodeFlat,lead,other,affineChange] <;> field_simp

theorem swap_d (h : lead d x ≠ 0) (k : (encodeFlat d x).1 ≠ 0) (j : C2) :
    fderiv ℝ (encodeFlat (!d)) x j =
      fderiv ℂ affineChange (encodeFlat d x) (fderiv ℝ (encodeFlat d) x j) := by
  have a := (encode_analytic d h).restrict_scalars ℝ
  have f : Continuous (lead d) := by cases d; exact continuous_fst; exact continuous_snd
  have e : encodeFlat (!d) =ᶠ[𝓝 x] affineChange ∘ encodeFlat d := by
    filter_upwards [f.continuousAt.eventually_ne h,
      (continuousAt_fst.comp a.continuousAt).eventually_ne k] with y m r
    exact encode_swap m r
  have b := (affineChange_analytic k).differentiableAt (by simp)
  rw [e.fderiv_eq,fderiv_comp _ (b.restrictScalars ℝ)
    (a.differentiableAt (by simp)),b.fderiv_restrictScalars ℝ]
  rfl

theorem switch (h : p.1 ≠ 0) (d : Bool) (v w : Spin) :
    innerField (!d) v w (affineChange p) = fderiv ℂ affineChange p (innerField d v w p) := by
  cases d
  · exact switch_field v w h
  have j : (affineChange p).1 ≠ 0 := inv_ne_zero h
  have e : affineChange ∘ affineChange =ᶠ[𝓝 p] id :=
    (continuous_fst.continuousAt.eventually_ne h).mono fun _ g => affineChange_twice g
  have q := e.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp _ ((affineChange_analytic j).differentiableAt (by simp))
    ((affineChange_analytic h).differentiableAt (by simp)),fderiv_id] at q
  have d := switch_field v w j
  rw [affineChange_twice h] at d
  rw [d]
  apply (LinearMap.injective_iff_surjective
    (f:=(fderiv ℂ affineChange (affineChange p)).toLinearMap)).mpr
      (show Function.Surjective (fderiv ℂ affineChange (affineChange p)) from
        fun x => ⟨_,DFunLike.congr_fun q x⟩)
  exact (DFunLike.congr_fun q _).symm

end Ricci5.Collar
