import Ricci5.KummerOrbitExceptionalProjection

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

def WeakModes (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (g : GaugeMetric) : Prop :=
  ∃ X : Tip → Resolved → Two,
    (∀ b, M.WeakRepresentative A u g b (X b)) ∧
    (∀ b w, SmoothCovector w → M.weakOrthogonal (M.projectedField A u b (X b)) (exactTest w)) ∧
    ∀ y, let R := M.limitTriple A u (M.atlas.frame y)
         let Ω := fun b => M.projectedField A u b (X b) y
         let Z := fun b j => modeEnd R (Ω b) j
         (∀ b, WedgeNormal R (Ω b)) ∧
         ∀ b j, (∀ v w, tripleMetric R (Z b j v) w = tripleMetric R (Z b j w) v) ∧
           LinearMap.trace ℝ C2 (Z b j) = 0 ∧
           ∀ c k, LinearMap.trace ℝ C2 (Z b j * Z c k) =
             (1:Mat) j k * (-2 * formPfCross (Ω b) (Ω c) /
               Complex.normSq (M.atlas.frame y).index.areaCoefficient)

theorem PointwiseSolution.weak_modes (sol : M.PointwiseSolution A a K q D H u)
    (ori : M.OrientedMetric A u) {p : Labels} {s : Tip → Bool} (h : M.Realizes p s)
    (hn : A * intersection p * Aᵀ = 1) (det : M.densityClose)
    (ha : 0 < a) (small : 4*(K * gain a)^2 < 1/16) (hp : ‖p‖ ≤ 1/8)
    (g : GaugeMetric) (gap : ∀ y, adjointGap (M.wedgeDensity y)) : M.WeakModes A u g := by
  have k : |K * gain a| ≤ 1/8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith
  choose X rep using sol.weak_representative h hn det ha k hp g gap
  refine ⟨X,rep,fun b => (rep b).projected_closed sol,fun y => ?_⟩
  have ac := M.atlas.frame_active y
  exact ⟨fun b => normalPart_orth (sol.unit _ ac) _,
    sol.mode_algebra ori _ ac (fun b => M.representativeField b (X b) y)⟩

open private component_bound from Ricci5.KummerFramingEstimates
open scoped Matrix.Norms.Operator

theorem prescribed_weak_modes {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_ricci_flat hc hC
  obtain ⟨ε,_,ep,_,shift⟩ := shifts (C:=C) (d:=2*d) (by positivity)
  have ne : (closedBall (0:Period) (C+2*d)).Nonempty := ⟨0,mem_closedBall_self (by positivity)⟩
  obtain ⟨q,_,top⟩ := (isCompact_closedBall _ _).exists_isMaxOn ne PoleFrame.mag_cont.continuousOn
  obtain ⟨ρ,ρp,get⟩ := uniform_adjoint_family (magnitude q)
  have tiny : ∀ᶠ R : ℝ in 𝓝 0, R^8 < ε :=
    (continuous_id.pow 8).continuousAt.eventually_lt continuousAt_const (by simpa using ep)
  obtain ⟨δ,δp,inc⟩ := Metric.mem_nhds_iff.mp tiny
  refine ⟨d,min r (min ρ δ),K,L,H,hp,hd,by positivity,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hR.2
  obtain ⟨rs,rd⟩ := lt_min_iff.mp rt
  have re : R^8 < ε := inc (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs,abs_of_pos hR.1]; exact rd))
  obtain ⟨s,N,P,atlas,info⟩ := fam R ⟨hR.1,rl⟩ p band
  refine ⟨s,N,P,atlas,?_⟩
  intro z hz
  obtain ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,per⟩ := info z hz
  have pb (b) : ‖p b‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg hC.le).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (component_bound _ _).trans (band b).2
  have ap := pow_pos hR.1 8
  let v := preimageShift (R^8) p z
  have hv : v ∈ ball (0:Labels) (2*d) := (shift _ ⟨ap,re⟩ p
    ((pi_norm_le_iff_of_nonneg hC.le).mpr pb) z (by simpa using hz)).1
  have bound (b) : magnitude (p b + v b) ≤ magnitude q := by
    have vb := (norm_le_pi_norm v b).trans (mem_ball_zero_iff.mp hv).le
    exact top (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add (pb b) vb)))
  obtain ⟨norm,gap⟩ := get R ⟨hR.1,rs⟩ p v s (N z) h bound
  exact ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,
    sol.weak_modes ori h hn det ap sq norm _ gap,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
