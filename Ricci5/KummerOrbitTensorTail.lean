import Ricci5.KummerOrbitTailTrace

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
local instance instTensorTailTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def TensorTail (M : IndependentMarking) (A : Mat) (u : OrbitSeq)
    (Q : Tip → GlobalModeForm) (a L : ℝ) : Prop :=
  ∀ b j (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y)), (∀ y, M.MetricBasis A u y (E y)) →
    ∀ N : ℝ, 0 < N →
      Real.sqrt (M.tensorTailMass A u Q a b j E (N*a)) ≤ L * (a/N + a^2)

theorem tensor_tail (d D : ℝ) (W : ℕ → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {M : IndependentMarking} {A : Mat} {u : OrbitSeq} {g : GaugeMetric}
      {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm} {a K q H J θ : ℝ},
      a ∈ Ioc (0:ℝ) 1 → M.PointwiseSolution A a K q H J u →
      M.GlobalModeData A u g X P Q → M.ModeIntegrals A u P Q → M.TensorCover A u Q a θ d D W →
      M.TensorTail A u Q a L := by
  obtain ⟨C,cp,h⟩ := tensor_tail_mass d D W
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro M A u g X P Q a K q H J θ ha sol data m cov b j E he N hp
  have ap := ha.1
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (h ha sol data m cov b j E he (N*a) (by positivity)).trans ?_⟩
  rw [mul_pow (Real.sqrt C),Real.sq_sqrt cp,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ cp
  calc
    _ = (a/N)^2 + (a^2)^2 := by field_simp
    _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ a/N by positivity) (sq_nonneg a)]


open scoped Matrix.Norms.Operator

theorem prescribed_spatial_tail {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r θ U : ℝ, ∃ W L : ℕ → ℝ, 0 < d ∧ 0 < r ∧ 0 < θ ∧ 0 ≤ U ∧ (∀ k, 0 ≤ W k) ∧ (∀ n, 0 ≤ L n) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (G : Labels → ModeIndex → ModeIndex → ℝ),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let seq := correctionOrbit T u
        (M u).Realizes (relativePeriod a p v) s ∧
        (∀ b side j, Integrable ((M u).fundamentalDensity A seq j b side) ∧
          (∫ z : ℂ, (M u).fundamentalDensity A seq j b side z) = relativePeriod a p u b j) ∧
        (M u).ParallelAtlas A seq ∧ (M u).OrientedMetric A seq ∧ (M u).RicciFlatAtlas A seq ∧
        (M u).HasMetricVolume A seq kummerVolume ∧
        ∃ X F Q, (M u).GlobalModeData A seq (RealGeometry.smoothMetric P) X F Q ∧
          (M u).PeriodModes A seq F Q (relativePeriod a p u) ∧
          (∀ b, (M u).ExceptionalDual b (F b)) ∧
          (M u).TensorCover A seq Q a θ (relativeFloor c) (shiftFactor c C) W ∧
          (M u).CoreCover A seq Q a (relativeFloor c) (shiftFactor c C) W ∧
          (M u).TensorTail A seq Q a U ∧
          (∃ E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y), ∀ y, (M u).MetricBasis A seq y (E y)) ∧
          (∀ E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y), (∀ y, (M u).MetricBasis A seq y (E y)) →
            (M u).tensorGram A seq Q E = G u) ∧
          ∀ n i l, ‖iteratedFDeriv ℝ n (fun w => G w i l - (if i = l then 1 else 0)) u‖ ≤ L n * a^4 := by
  obtain ⟨d,r,θ,W,dp,rp,tp,wp,f⟩ := prescribed_tensor_spatial hc hC
  choose L lp bd using uniform_trace_jets hC d
  obtain ⟨U,up,tail⟩ := tensor_tail (relativeFloor c) (shiftFactor c C) W
  refine ⟨d,min r 1,θ,U,W,L,dp,lt_min rp one_pos,tp,up,wp,lp,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,fam⟩ := f R ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ p band
  have ha : R^8 ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos hr.1 _,pow_le_one₀ hr.1.le (hr.2.le.trans (min_le_right _ _))⟩
  let G := fun u i l => (if i = l then 1 else 0) + gramPolynomial i l (relativePeriod (R^8) p u)
  have g : RealizesGram (R^8) p d G := by
    intro u hu
    obtain ⟨_,_,_,_,_,_,X,F,Q,data,period,_⟩ := fam u hu
    exact ⟨M u,_,_,_,X,F,Q,data,period,funext fun i => funext fun l => (period.entries i l).symm⟩
  refine ⟨s,M,P,T,G,atlas,?_⟩
  intro u hu
  obtain ⟨h,per,par,ori,ric,⟨_,_,_,_,sol⟩,X,F,Q,data,period,dual,cov,core⟩ := fam u hu
  choose E he using data.metricBasis
  refine ⟨h,per,par,ori,ric,sol.metricVolume,X,F,Q,data,period,dual,cov,core,
    tail ha sol data period.toModeIntegrals cov,⟨E,he⟩,?_,
    fun n => bd n _ p (fun b => (band b).2) G g u hu⟩
  intro H hH
  rw [data.tensorGram_eq period.toModeIntegrals H hH]
  exact funext fun i => funext fun l => period.entries i l

end Ricci5.Kummer.Forms.IndependentMarking
