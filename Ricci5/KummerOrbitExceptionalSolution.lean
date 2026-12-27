import Ricci5.KummerOrbitExceptionalWeak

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

def representativeField (M : IndependentMarking) (b : Tip) (X : Resolved → Two) :=
  M.atFrame (M.exceptionalSeed b) + X

structure WeakRepresentative (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (g : GaugeMetric) (b : Tip) (X : Resolved → Two) : Prop where
  approximation : ∃ (w : ℕ → RealCovector) (B : ℝ), 0 < B ∧
    (∀ n, SmoothCovector (w n) ∧ M.weightedCodifferential g (w n) = 0 ∧
      (∫ y, M.seedResidual A u b (w n) y ∂flatMeasure) ≤ (1/64)^n * B ∧
      ∀ m, (∫ y, M.exactEnergy (w (n+m)-w n) y ∂flatMeasure) ≤ (1/64)^n * (40*B)) ∧
    ∀ᵐ y ∂flatMeasure, Tendsto (fun n => M.atFrame (exactTest (w n)) y) atTop (𝓝 (X y))
  exact : ∀ v, SmoothCovector v → M.weakOrthogonal X (exactTest v)
  moments : ∀ j, M.weakOrthogonal X (M.markedTest (component j))
  closed : ∀ v, SmoothCovector v → M.weakOrthogonal (M.representativeField b X) (exactTest v)
  equation : ∀ᵐ y ∂flatMeasure, ∀ j, framePair (M.atlas.frame y)
    (M.representativeField b X y) (M.limitTriple A u (M.atlas.frame y) j) = M.seedMoment A u b j

theorem PointwiseSolution.weak_representative (sol : M.PointwiseSolution A a K q D H u)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) (ha : 0 < a) (small : |K * gain a| ≤ 1/8) (hp : ‖p‖ ≤ 1/8)
    (g : GaugeMetric) (gap : ∀ y, adjointGap (M.wedgeDensity y)) (b : Tip) :
    ∃ X, M.WeakRepresentative A u g b X := by
  obtain ⟨B,bp,w,e⟩ := sol.residual_sequence h hn det ha small hp g gap b
  have hw (n) : SmoothCovector (w n) := (e n).1
  have tail (n m : ℕ) : (∫ y, M.exactEnergy (w (n+m)-w n) y ∂flatMeasure) ≤
      (1/64)^n * (40*B) := by
    apply (sol.residual_coercive h hn det ha small b (hw n) (hw (n+m))).trans
    have z := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (Nat.le_add_right n m)) bp.le
    linarith only [z,(e n).2.2,(e (n+m)).2.2]
  let W : ℕ → SmoothPotentialTriple := fun n => ⟨fun _ => w n,fun _ => hw n⟩
  have step (n) : M.energyGap (W (n+1)) (W n) ≤ (1/64)^n * (120*B) := by
    simp only [energyGap,tripleEnergy,W,Pi.sub_apply,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,integral_const_mul]
    push_cast
    linarith only [tail n 1]
  let X := fun y => M.atlasLimit W y 0
  have cv : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => M.atFrame (exactTest (w n)) y) atTop (𝓝 (X y)) := by
    filter_upwards [M.frame_gap_limit h W (by norm_num) (by norm_num) step] with y hy
    obtain ⟨Y,_,_,t⟩ := hy
    have c : FrameConverges W (M.atlas.frame y) :=
      ⟨Y,tendsto_pi_nhds.mpr (fun j => (t j).1)⟩
    exact tendsto_pi_nhds.mp c.limit 0
  have st := stokes_of_energy_tail h det hw (fun n => tail n 1) cv
  refine ⟨X,⟨w,B,bp,fun n => ⟨hw n,(e n).2.1,(e n).2.2,tail n⟩,cv⟩,st.1,st.2,
    fun v hv => (M.seed_stokes b hv).add (st.1 v hv),?_⟩
  have nn (n y) : 0 ≤ M.seedResidual A u b (w n) y := by
    unfold seedResidual rowSquare dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have tz := residual_ae_zero nn (fun n => sol.residual_integrable b (hw n)) (fun n => (e n).2.2)
  filter_upwards [cv,tz] with y cy zy
  exact rows_limit_of_residual hn cy zy

end Ricci5.Kummer.Forms.IndependentMarking
