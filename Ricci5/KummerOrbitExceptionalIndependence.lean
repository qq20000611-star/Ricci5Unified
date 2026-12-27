import Ricci5.KummerOrbitExceptionalDiagonal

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
    {P Q : Tip → GlobalModeForm}

theorem mode_coefficients_zero (m : Tip → Period) (a : Tip → ℝ)
    (h : ∀ c, (∑ b, a b * ((-4) * ((if b = c then -1/2 else 0) - m c ⬝ᵥ m b))) = 0)
    (b : Tip) : a b = 0 := by
  let v := ∑ i, a i • m i
  have r (i : Tip) : 2*a i + 4*(m i ⬝ᵥ v) = 0 := by
    rw [←h i]
    unfold v
    rw [dotProduct_sum,Finset.mul_sum]
    have e (j : Tip) : a j * ((-4) * ((if j = i then -1/2 else 0) - m i ⬝ᵥ m j)) =
        (if j = i then 2*a j else 0) + 4*(m i ⬝ᵥ (a j • m j)) := by
      rw [dotProduct_smul,smul_eq_mul]
      split <;> ring
    simp_rw [e]
    rw [Finset.sum_add_distrib]
    simp
  have t : v ⬝ᵥ v = ∑ i, a i * (m i ⬝ᵥ v) := by
    conv => lhs; lhs; unfold v
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul]
  have n : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  rw [t] at n
  have e : ∑ i, a i * (m i ⬝ᵥ v) = ∑ i, -(a i)^2/2 := by
    apply Finset.sum_congr rfl
    intro i _
    linear_combination a i / 4 * r i
  rw [e] at n
  have l := Finset.single_le_sum (f:=fun i => (a i)^2/2)
    (fun i _ => by positivity) (Finset.mem_univ b)
  simp only [neg_div,Finset.sum_neg_distrib] at n
  nlinarith

theorem ModeIntegrals.end_zero (d : M.ModeIntegrals A u P Q) (ori : M.OrientedMetric A u)
    (a : Tip × Fin 3 → ℝ)
    (h : ∑ i, a i • M.globalModeTensor A u (Q i.1) i.2 = 0) (y : Resolved) :
    (∑ i, a i • M.globalModeEnd A u (Q i.1) i.2 y) = 0 := by
  apply LinearMap.ext
  intro v
  let z := (∑ i, a i • M.globalModeEnd A u (Q i.1) i.2 y) v
  change z = 0
  by_contra nz
  have r := congrArg (fun T : ∀ y, RTangent y → RTangent y → ℝ => T y v z) h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at r
  have e : M.limitMetric A u y z z = 0 := by
    change M.limitMetric A u y ((∑ i, a i • M.globalModeEnd A u (Q i.1) i.2 y) v) z = 0
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul,d.lower]
    exact r
  exact (ori.positive y z nz).ne' e

theorem ModeIntegrals.independent (d : M.ModeIntegrals A u P Q) (ori : M.OrientedMetric A u) :
    LinearIndependent ℝ (fun i : Tip × Fin 3 => M.globalModeTensor A u (Q i.1) i.2) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  obtain ⟨b,k⟩ := i
  apply mode_coefficients_zero (M.seedMoment A u) (fun x => a (x,k)) _ b
  intro c
  let f (i : Tip × Fin 3) := M.modeTrace A u (Q i.1) (Q c) i.2 k
  have z (y : Resolved) : (∑ i, a i * f i y) = 0 := by
    have e := congrArg (fun T : Module.End ℝ (RTangent y) =>
      LinearMap.trace ℝ (RTangent y) (T * M.globalModeEnd A u (Q c) k y)) (d.end_zero ori a h y)
    simpa only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,zero_mul,map_zero,
      f,modeTrace] using e
  have it (i : Tip × Fin 3) (_ : i ∈ Finset.univ) :
      Integrable (fun y => a i * f i y) flatMeasure :=
    (d.trace i.1 c i.2 k).1.const_mul _
  have e : (∑ i, a i * ∫ y, f i y ∂flatMeasure) = 0 := by
    simp_rw [←integral_const_mul]
    rw [←integral_finsetSum _ it]
    simp_rw [z]
    exact integral_zero _ _
  rw [Fintype.sum_prod_type] at e
  simpa [f,fun b j => (d.trace b c j k).2,seedIntersection_eq,Matrix.one_apply,
    ite_mul,mul_ite] using e

def modeFamily (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (Q : Tip → GlobalModeForm) (i : Tip × Fin 3) :=
  M.globalModeTensor A u (Q i.1) i.2

theorem ModeIntegrals.span_dimension (d : M.ModeIntegrals A u P Q) (ori : M.OrientedMetric A u) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (M.modeFamily A u Q))) = 48 := by
  have li : LinearIndependent ℝ (M.modeFamily A u Q) := d.independent ori
  rw [finrank_span_eq_card li,Fintype.card_prod,card_tip,Fintype.card_fin]

theorem ModeIntegrals.half_trace (d : M.ModeIntegrals A u P Q) (b c : Tip) (j k : Fin 3) :
    (∫ y, M.modeTrace A u (Q b) (Q c) j k y ∂flatMeasure) / 2 =
      (if (b,j) = (c,k) then 1 else 0) +
        (1:Mat) j k * 2 * (M.seedMoment A u c ⬝ᵥ M.seedMoment A u b) := by
  rw [(d.trace b c j k).2,seedIntersection_eq,Matrix.one_apply]
  by_cases h : b = c <;> by_cases g : j = k <;> simp [h,g] <;> ring

structure IndependentModes (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (P Q : Tip → GlobalModeForm) : Prop extends M.ModeIntegrals A u P Q where
  lin : LinearIndependent ℝ (M.modeFamily A u Q)
  dim : Module.finrank ℝ (Submodule.span ℝ (Set.range (M.modeFamily A u Q))) = 48
  gram : ∀ b c j k, (∫ y, M.modeTrace A u (Q b) (Q c) j k y ∂flatMeasure) / 2 =
    (if (b,j) = (c,k) then 1 else 0) +
      (1:Mat) j k * 2 * (M.seedMoment A u c ⬝ᵥ M.seedMoment A u b)

theorem ModeIntegrals.upgrade (d : M.ModeIntegrals A u P Q) (ori : M.OrientedMetric A u) :
    M.IndependentModes A u P Q :=
  ⟨d,d.independent ori,d.span_dimension ori,d.half_trace⟩

open scoped Matrix.Norms.Operator
theorem prescribed_independent_modes {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
            (M u).IndependentModes A seq Pp Q) ∧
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
    ker,⟨X,Pp,Q,dg,(dg.integrals sol h det ori).upgrade ori⟩,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
