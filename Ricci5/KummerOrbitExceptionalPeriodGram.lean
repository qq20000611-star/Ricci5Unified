import Ricci5.KummerOrbitExceptionalMixedIntegral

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


variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {p : Labels} {σ : Tip → Bool} {g : GaugeMetric}
  {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

theorem GlobalModeData.seedMoment_period (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (ha : 0 < a) (stay : ∀ n, M.WeightedEnergyBall a K (u n)) (ori : M.OrientedMetric A u)
    (b : Tip) (j : Fin 3) (s : Bool) :
    M.seedMoment A u b j = -(∫ z : ℂ, M.fundamentalDensity A u j b s z)/2 := by
  rw [sol.fundamental_density ori.positiveSign,
    (limit_period h det ha stay sol.convergence A b s j).2,M.axis_period h,
    d.seedMoment_eq sol h det ha stay]

abbrev ModeIndex := Tip × Fin 3

def gramPolynomial (i l : ModeIndex) (p : Labels) : ℝ :=
  (1:Mat) i.2 l.2 * (p l.1 ⬝ᵥ p i.1) / 2

def halfTraceGram (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (Q : Tip → GlobalModeForm) (i l : ModeIndex) : ℝ :=
  (∫ y, M.modeTrace A u (Q i.1) (Q l.1) i.2 l.2 y ∂flatMeasure) / 2

structure PeriodModes (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (P Q : Tip → GlobalModeForm) (ξ : Labels) : Prop extends M.IndependentModes A u P Q where
  moments : ∀ b j, M.seedMoment A u b j = -(ξ b j)/2
  entries : ∀ i l, M.halfTraceGram A u Q i l =
    (if i = l then 1 else 0) + gramPolynomial i l ξ

theorem GlobalModeData.periodModes (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (ha : 0 < a) (stay : ∀ n, M.WeightedEnergyBall a K (u n)) (ori : M.OrientedMetric A u)
    {ξ : Labels} (per : ∀ b side j, Integrable (M.fundamentalDensity A u j b side) ∧
      (∫ z : ℂ, M.fundamentalDensity A u j b side z) = ξ b j) :
    M.PeriodModes A u P Q ξ := by
  have data := (d.integrals sol h det ori).upgrade ori
  have mom (b j) : M.seedMoment A u b j = -(ξ b j)/2 := by
    rw [d.seedMoment_period sol h det ha stay ori b j false,(per b false j).2]
  refine ⟨data,mom,?_⟩
  rintro ⟨b,j⟩ ⟨c,k⟩
  change (∫ y, M.modeTrace A u (Q b) (Q c) j k y ∂flatMeasure) / 2 = _
  rw [data.gram]
  simp only [gramPolynomial,dotProduct,Fin.sum_univ_three,mom]
  ring

theorem PeriodModes.factored {p v : Labels} (d : M.PeriodModes A u P Q (relativePeriod a p v))
    (i l : ModeIndex) : M.halfTraceGram A u Q i l - (if i = l then 1 else 0) =
      a^4 • gramPolynomial i l (p+v) := by
  rw [d.entries,add_sub_cancel_left]
  simp only [gramPolynomial,relativePeriod,Pi.add_apply,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

open scoped Matrix.Norms.Operator
theorem prescribed_period_modes {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H : ℝ, 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let q := 4*(K*gain a)^2
        (M u).Realizes (relativePeriod a p v) s ∧ (M u).densityClose ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift a p) u ∧
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer a (p + preimageShift a p z)) u ∧
        q < 1/16 ∧
        ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
          let seq := fun n : ℕ => T^[n] originTriple
          (∀ α γ, T α = γ ↔ (M u).SolvesBalanceStep (RealGeometry.smoothMetric P) A α γ) ∧
          (∀ n, (M u).WeightedEnergyBall a K (seq n)) ∧
          (M u).OrbitPatches seq ∧ (M u).CapOrbitJets seq a (1/64) H ∧
          (M u).PointwiseSolution A a K q (4*(L*R^60)) H seq ∧
          (M u).ClassicalTriple A seq ∧ (M u).ParallelAtlas A seq ∧
          (M u).OrientedMetric A seq ∧ (M u).RicciFlatAtlas A seq ∧
          (M u).WeakModes A seq (RealGeometry.smoothMetric P) ∧
          (M u).KernelModes A seq (RealGeometry.smoothMetric P) ∧
          (∃ X Pp Q, (M u).GlobalModeData A seq (RealGeometry.smoothMetric P) X Pp Q ∧
            (M u).PeriodModes A seq Pp Q (relativePeriod a p u)) ∧
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_global_modes hc hC
  refine ⟨d,r,K,L,H,hp,hd,rp,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨s,N,P,atlas,info⟩ := fam R hR p band
  refine ⟨s,N,P,atlas,?_⟩
  intro z hz
  obtain ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,ker,⟨X,Pp,Q,dg⟩,per⟩ := info z hz
  exact ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,
    ker,⟨X,Pp,Q,dg,dg.periodModes sol h det (pow_pos hR.1 8) stay ori per⟩,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
