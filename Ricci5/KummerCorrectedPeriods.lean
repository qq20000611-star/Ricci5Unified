import Ricci5.KummerBoltPullback

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Invariance of all exceptional periods for the same corrected triple used
in the pointwise Gram equation. The affine densities are absolutely integrable. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def correctedDensity (M : IndependentMarking) (A : Mat) (a : Potentials)
    (i : Fin 3) (b : Tip) (s : Bool) (z : ℂ) : ℝ :=
  M.correctedTest A a i (.cap b s) (boltParameter z).val ![boltInc 1,boltInc Complex.I]

theorem correctedDensity_eq (M : IndependentMarking) (A : Mat) {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (i : Fin 3) (b : Tip) (s : Bool) :
    M.correctedDensity A a i b s =
      fun z => M.axisDensity (A i) b s z + planeCurl (boltOne (a i) b s) z := by
  funext z
  let F : SurfaceFrame (exceptionalLine b s z) := ⟨.cap b s,boltParameter z,rfl⟩
  have active : exceptionalLine b s z ∈ F.index.active M.atlas.S := mem_univ _
  unfold correctedDensity correctedTest axisDensity planeCurl boltOne
  dsimp only [Pi.add_apply]
  rw [ContinuousAlternatingMap.add_apply,M.form_in_frame (e:=axis (A i)) rfl F active,
    dOne_pull boltInc.contDiff.contDiffAt (show ContDiffAt ℝ ∞ (covChart (a i) (.cap b s))
      (boltInc z) from ha i F),boltInc.fderiv]
  have hv (v : ℂ) : F.components (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b s) z v) =
      boltInc v := exceptionalLine_components b s z v
  rw [hv,hv]
  exact congrArg (· + dOne (covChart (a i) F.index) (boltInc z) ![boltInc 1,boltInc Complex.I])
    (bundled_apply ((M.tip (index F.index)).field_exact _ F.index F.parameter.val) _ _)

theorem axisDensity_integrable (M : IndependentMarking) (u : Period) (b : Tip) (s : Bool) :
    Integrable (M.axisDensity u b s) := by
  let P := (M.tip b).scale
  let e := star (M.tip b).rotation * axis u * (M.tip b).rotation
  have eq : M.axisDensity u b s = boltDensity P e b s := by
    funext z
    let L := mfderiv 𝓘(ℂ) complexModel (exceptionalLine b s) z
    have he := M.form_agrees (e:=axis u) rfl (.cap b s) (boltParameter z)
      (mem_univ _) (L (1:ℂ)) (L Complex.I)
    exact he.trans ((M.tip b).form_on_bolt (e:=axis u) rfl b s z _ _)
  rw [eq]
  rw [show boltDensity P e b s = fun z => e.imI * (P.a^2/(CapMetric.weight z)^2) from
    funext fun z => boltDensity_eq P e b s z]
  apply Integrable.const_mul
  apply Integrable.of_integral_ne_zero
  rw [exceptional_chart_area]
  exact (mul_pos Real.pi_pos (pow_pos P.ha 2)).ne'

theorem corrected_period (M : IndependentMarking) (A : Mat) {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (i : Fin 3) (b : Tip) (s : Bool) :
    Integrable (M.correctedDensity A a i b s) ∧
    (∫ z, M.correctedDensity A a i b s z) = ∫ z, M.axisDensity (A i) b s z := by
  rw [M.correctedDensity_eq A ha]
  obtain ⟨ib,eb⟩ := bolt_stokes (ha i) b s
  have ia := M.axisDensity_integrable (A i) b s
  exact ⟨ia.add ib,by rw [integral_add ia ib,eb,add_zero]⟩

theorem corrected_regular (M : IndependentMarking) (A : Mat) {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (i : Fin 3) :
    M.RegularTest (M.correctedTest A a i) where
  smooth F := ((M.marked_regular (e:=axis (A i)) rfl).smooth F).add
    ((M.exact_regular (ha i)).smooth F)
  natural F G hf hg u v := by
    simp only [correctedTest,Pi.add_apply,ContinuousAlternatingMap.add_apply]
    exact congrArg₂ (· + ·) ((M.marked_regular (e:=axis (A i)) rfl).natural F G hf hg u v)
      ((M.exact_regular (ha i)).natural F G hf hg u v)

theorem corrected_closed (M : IndependentMarking) (A : Mat) {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (i : Fin 3) {y : Resolved} (F : SurfaceFrame y) :
    extDeriv (M.correctedTest A a i F.index) F.parameter.val = 0 := by
  obtain ⟨sm,cl⟩ := M.smooth_closed (axis (A i)) F.index
  change extDeriv (bundled (M.field (axis (A i)) F.index) +
    dOne (covChart (a i) F.index)) F.parameter.val = 0
  rw [extDeriv_add (sm.differentiable (by simp) _)
    ((dOne_smoothAt (ha i F)).differentiableAt (by simp)),cl,dOne_closed (ha i F)]
  simp

end Ricci5.Kummer.Forms.IndependentMarking
