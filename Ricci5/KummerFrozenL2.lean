import Ricci5.KummerPlancherelJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Frozen first-order estimates in the original four real coordinates,
with the actual chart measure. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

def waveWindow : Space ≃L[ℝ] C2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).trans windowLinear

theorem waveWindow_measure : MeasurePreserving waveWindow volume windowHaar :=
  (show MeasurePreserving windowLinear volume windowHaar from
    ⟨windowLinear.continuous.measurable,rfl⟩).comp (PiLp.volume_preserving_ofLp (Fin 4))

theorem waveWindow_integral (f : C2 → ℝ) :
    (∫ x : Space, f (waveWindow x)) = ∫ x, f x ∂windowHaar :=
  waveWindow_measure.integral_comp waveWindow.toHomeomorph.measurableEmbedding f

def liftWave {f : C2 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Wave :=
  ((hc.comp_isClosedEmbedding waveWindow.toHomeomorph.isClosedEmbedding).comp_left
    (map_zero Complex.ofRealCLM)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hf.comp waveWindow.contDiff))

def jetDirections (i : Fin 4) : Space := waveWindow.symm (tangentBasis i)

theorem liftWave_deriv {f : C2 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin 4) (x : Space) :
    (∂_{jetDirections i} (liftWave hf hc)) x =
      (fderiv ℝ f (waveWindow x) (tangentBasis i) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (Complex.ofRealCLM ∘ (f ∘ waveWindow)) x (jetDirections i) = _
  have df := hf.differentiable (by simp)
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt ((df _).comp x waveWindow.differentiableAt),
    fderiv_comp x (df _) waveWindow.differentiableAt,Complex.ofRealCLM.fderiv,waveWindow.fderiv]
  simp [jetDirections]

abbrev ChartVector := Fin 4 → C2 → ℝ
def firstJetAt (u : ChartVector) (x : C2) (d : JetIndex) :=
  fderiv ℝ (u d.2) x (tangentBasis d.1)

theorem complexEnergy_real {ι : Type} [Fintype ι] (v : ι → ℝ) :
    complexEnergy (fun i => (v i : ℂ)) = realEnergy v := by
  simp [complexEnergy,realEnergy,Real.norm_eq_abs,sq_abs]

theorem RankOneBound.frozen_L2 {A : SystemMatrix} {c : ℝ} (h : RankOneBound A c)
    {u : ChartVector} (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hc : ∀ j, HasCompactSupport (u j)) :
    (∫ x, realEnergy (firstJetAt u x) ∂windowHaar) ≤
      c * ∫ x, realEnergy (jetAction A (firstJetAt u x)) ∂windowHaar := by
  let w := fun j => liftWave (hu j) (hc j)
  have der (i : JetIndex) (x : Space) :
      waveJet jetDirections w i x = (firstJetAt u (waveWindow x) i : ℂ) :=
    liftWave_deriv (hu i.2) (hc i.2) i.1 x
  have out (k : Fin 4) (x : Space) :
      waveAction A (waveJet jetDirections w) k x =
        (jetAction A (firstJetAt u (waveWindow x)) k : ℂ) := by
    rw [waveAction_apply]
    simp only [der,complexAction,jetAction,Complex.ofReal_sum,Complex.ofReal_mul]
  have bd := h.schwartz jetDirections w
  simp only [out,der,complexEnergy_real] at bd
  rw [←waveWindow_integral (fun x => realEnergy (firstJetAt u x)),
    ←waveWindow_integral (fun x => realEnergy (jetAction A (firstJetAt u x)))]
  exact bd

end Ricci5.Kummer.Forms.IndependentMarking
