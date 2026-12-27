import Ricci5.KummerSchauderEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Each value read in a valid scale chart is determined by the
covector at one surface point. The point is chosen before the forms. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine Annular
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder LocalMetric.ShiftedSlice

private theorem representative_point (i : ChartIndex) {w : C2} (hw : w ∈ i.domain) :
    ∃ z : Resolved, ∀ f g : OneForm, f z = g z → representative f i w = representative g i w := by
  let p : i.domain := ⟨w,hw⟩
  refine ⟨i.param p,fun f g e => ?_⟩
  change representative f i p.val = representative g i p.val
  rw [representative_at,representative_at]
  exact congrArg (chartCoeffs (i.atParam p)) e

theorem patch_point {P : BackgroundScale} {A : SchauderPatch} {y : Resolved} {δ : ℝ}
    (valid : A.valid P y δ) (ν : ℝ) {x : E} (hx : x ∈ ball A.center δ) :
    ∃ z : Resolved, ∀ f g : OneForm, f z = g z → A.read P ν f x = A.read P ν g x := by
  have inside := valid.2.2 (ball_subset_closedBall hx)
  cases A with
  | flat a =>
    have reg : quotientPoint (wrap x) ∈ regular := inside.1
    obtain ⟨z,atZ⟩ := representative_point (.window (wrap x)) (window_origin reg)
    exact ⟨z,fun f g e => congrArg coeff (atZ f g e)⟩
  | cap b i a =>
    have dom : CapHodgeScale.linear P.a (coord.symm x) ∈ affineDomain := inside.1
    obtain ⟨z,atZ⟩ := representative_point (.cap b i) dom
    exact ⟨z,fun f g e =>
      congrArg (fun w => coeff (FibreWeight.multiplier P.a (-ν) • CapHodgeScale.linear P.a w))
        (atZ f g e)⟩
  | cone b i r a =>
    have hr : 0 < r := valid.1.1.1
    have ne : x ≠ 0 := by
      have hl : lead i (coord.symm x) ≠ 0 := inside.1
      rintro rfl
      cases i <;> simp [lead] at hl
    let p := coord.symm (Dilation.coord 0 r x)
    have hp : p ≠ 0 := by
      apply (map_ne_zero_iff coord.symm coord.symm.injective).mpr
      simpa only [Dilation.coord,zero_add] using smul_ne_zero hr.ne' ne
    have dom : encodeFlat (side p) p ∈ affineDomain := by
      change radiusSq _ < _
      rw [(encode_pullbacks _ (side_valid hp)).1,← mass_coord]
      simp only [p,ContinuousLinearEquiv.apply_symm_apply,Dilation.coord,zero_add]
      exact inside.2
    obtain ⟨z,atZ⟩ := representative_point (.cap b (side p)) dom
    refine ⟨z,fun f g e => ?_⟩
    have eq : inLift f b (side p) p = inLift g b (side p) p := by
      rw [inLift,inLift,atZ f g e]
    exact congrArg (fun w => r^ν • coeff w) eq

end Ricci5.Kummer.RealGeometry
