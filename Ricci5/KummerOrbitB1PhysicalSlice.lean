import Ricci5.KummerOrbitB1PhysicalRates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instOrbitB1PhysicalSliceTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! A slice with its actual metric, periods, harmonic representatives, and
Lichnerowicz modes on the marked resolution, in arbitrary length units. -/

namespace Length
variable {P : BackgroundScale} {R l : ℝ} {t : ModeSlice P R} {ξ : Labels}

def model (l : ℝ) (t : ModeSlice P R) (j : Fin 3) : WedgeTest :=
  fun i => l^2 • t.M.markedTest (component j) i

theorem closed_model (l : ℝ) (t : ModeSlice P R) (j : Fin 3) :
    t.M.ClosedProbe (model l t j) := by
  have h := t.closed_model j
  refine ⟨⟨fun F => (h.1.smooth F).const_smul (l^2),?_⟩,?_⟩
  · intro y F G hf hg u v
    exact congrArg (fun z : ℝ => l^2 * z) (h.1.natural F G hf hg u v)
  · intro y F
    rw [model,extDeriv_smul,h.2 F,smul_zero]

theorem flat_model (l : ℝ) (t v : ModeSlice P R) (j : Fin 3) (w u : Torus) (x y : C2) :
    model l t j (.window w) x = model l v j (.window u) y := by
  rw [model,model,Pi.smul_apply,Pi.smul_apply,t.flat_model v]

def PhysicalAtlas (l : ℝ) (t : ModeSlice P R) : Prop :=
  ∀ y, ∃ s Γ F, y ∈ ModeSite.region s ∧ HarmonicWindow t.M t.A t.seq t.X s Γ F ∧
    PhysicalWindow l (s.triple t.M t.A t.seq) Γ (s.full t.M t.A t.seq F) F ∧
    ∀ z, ∀ hz : z ∈ s.region,
      (∀ v w, physicalMetric l t z (s.basis hz v) (s.basis hz w) =
        patchMetric (expand l ∘ s.triple t.M t.A t.seq) (s.coord z) v w) ∧
      (∀ j v, t.M.limitOperator t.A t.seq j z (s.basis hz v) =
        s.basis hz (patchOp (expand l ∘ s.triple t.M t.A t.seq) j (s.coord z) v)) ∧
      ∀ b, t.F b z = s.atTangent (s.full t.M t.A t.seq F b) hz ∧
        t.Q b z = s.atTangent (F b) hz ∧
        ∀ j v w, t.M.globalModeTensor t.A t.seq (t.Q b) j z (s.basis hz v) (s.basis hz w) =
          Mode.tensor (expand l ∘ s.triple t.M t.A t.seq) (F b) j (s.coord z) v w

theorem atlas (hl : 0 < l) (t : ModeSlice P R) : PhysicalAtlas l t := by
  intro y
  obtain ⟨s,Γ,F,hy,h,w⟩ := t.data.atlas y
  have k := physical h hl
  refine ⟨s,Γ,F,hy,h,k,?_⟩
  intro z hz
  refine ⟨?_,?_,?_⟩
  · intro v u
    rw [physicalMetric_eval,(w z hz).1,k.metric _ hz.2]
  · intro j v
    rw [k.operator _ hz.2]
    exact ModeSite.operator h.active t.sol hz (h.flat _ hz.2).data.patch.unit j v
  · intro b
    obtain ⟨p,q,r⟩ := (w z hz).2 b
    refine ⟨p,q,?_⟩
    intro j v u
    rw [k.tensor b j _ hz.2]
    exact r j v u

structure PhysicalSlice (l : ℝ) (t : ModeSlice P R) (ξ : Labels) : Prop where
  normalized : B1Slice t ((l^2)⁻¹ • ξ)
  positive : ∀ y (v : RTangent y), v ≠ 0 → 0 < physicalMetric l t y v v
  symmetric : ∀ y v w, physicalMetric l t y v w = physicalMetric l t y w v
  isometry : ∀ y j v w, physicalMetric l t y (t.M.limitOperator t.A t.seq j y v)
    (t.M.limitOperator t.A t.seq j y w) = physicalMetric l t y v w
  forms : ∀ {y : Resolved} (F : SurfaceFrame y), y ∈ F.index.active t.M.atlas.S →
    ∀ j v w, fundamental l t j y v w =
      expand l (t.M.limitTriple t.A t.seq F) j ![realFrame F v,realFrame F w]
  volume : ∀ {y : Resolved} (F : SurfaceFrame y), y ∈ F.index.active t.M.atlas.S →
    (measure l).restrict F.chart.source = ENNReal.ofReal (volumeDensity l t F) •
      (windowHaar.restrict F.chart.target).map F.chart.symm
  closed : ∀ j, t.M.ClosedProbe (model l t j)
  periods : ∀ b side j, Integrable (density l t j b side) ∧
    (∫ z : ℂ, density l t j b side z) = ξ b j
  harmonic : PhysicalAtlas l t
  dual : ∀ b, t.M.ExceptionalDual b (t.F b)
  dimension : Module.finrank ℝ (Submodule.span ℝ (Set.range (t.M.modeFamily t.A t.seq t.Q))) = 48
  basis : ∃ E, isFrame l t E

theorem slice (hl : 0 < l) (h : B1Slice t ξ) : PhysicalSlice l t (l^2 • ξ) := by
  refine ⟨by rwa [inv_smul_smul₀ (pow_pos hl 2).ne'],fun y v hv =>
    mul_pos (pow_pos hl 2) (h.metric.positive y v hv),?_,?_,?_,metric_volume l t,
    closed_model l t,period_rescale h l,atlas hl t,h.dual,h.modes.dim,exists_frame hl t⟩
  · intro y v w
    rw [physicalMetric_eval,physicalMetric_eval,h.metric.symmetric y v w]
  · intro y j v w
    rw [physicalMetric_eval,physicalMetric_eval,h.metric.isometry]
  · intro y F hf j v w
    change l^2 * t.M.fundamentalPair t.A t.seq j y v w =
      (l^2 • t.M.limitTriple t.A t.seq F j) _
    rw [h.metric.forms F hf,ContinuousAlternatingMap.smul_apply,smul_eq_mul]

end Length

end Ricci5.Kummer.Forms.IndependentMarking
