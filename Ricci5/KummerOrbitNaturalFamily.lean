import Ricci5.KummerOrbitNaturalCoordinates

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


open scoped Matrix.Norms.Operator

def measuredPeriods (a : ℝ) (p : Labels) (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (side : Bool)
    (u : Labels) : Labels := fun b i =>
  ∫ z : ℂ, (M u).fundamentalDensity (normalizer a (p+u))
    (fun n => (T u)^[n] originTriple) i b side z

def NaturalSolution (M : IndependentMarking) (P : BackgroundScale) (s : Tip → Bool)
    (p u : Labels) (R K L H θ J B Z D W Y N : ℝ)
    (T : SmoothPotentialTriple → SmoothPotentialTriple) : Prop :=
    let a := R^8
    let A := normalizer a (p+u)
    let q := 4*(K*gain a)^2
    let seq := fun n : ℕ => T^[n] originTriple
    (∀ b side i, Integrable (M.fundamentalDensity A seq i b side) ∧
      (∫ z : ℂ, M.fundamentalDensity A seq i b side z) = correctedPeriods a p u b i) ∧
    M.Realizes (relativePeriod a p u) s ∧ M.densityClose ∧
    A * intersection (relativePeriod a p u) * Aᵀ = 1 ∧
    q < 1/16 ∧
    (∀ α γ, T α = γ ↔ M.SolvesBalanceStep (RealGeometry.smoothMetric P) A α γ) ∧
    (∀ n, M.WeightedEnergyBall a K (seq n)) ∧
    M.OrbitPatches seq ∧ M.CapOrbitJets seq a (1/64) H ∧
    M.PointwiseSolution A a K q (4*(L*R^60)) H seq ∧
    M.ScaledOrbit a θ J seq ∧ M.SpatialTriple A a θ B seq ∧
    M.CapFrameBound a Z (1/64) ∧ M.MetricEstimate A a θ B D seq ∧
    M.MetricSpatial A a θ B W seq ∧ M.RawSpatial A a θ Y N seq ∧
    M.ClassicalTriple A seq ∧ M.ParallelAtlas A seq ∧
    M.OrientedMetric A seq ∧ M.RicciFlatAtlas A seq ∧
    M.WeakModes A seq (RealGeometry.smoothMetric P) ∧
    M.KernelModes A seq (RealGeometry.smoothMetric P) ∧
    (∃ X Pp Q, M.GlobalModeData A seq (RealGeometry.smoothMetric P) X Pp Q ∧
      M.PeriodModes A seq Pp Q (correctedPeriods a p u) ∧
      ∀ b, M.ExceptionalDual b (Pp b))

theorem natural_spatial_metrics {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ S : ℕ → ℝ, (∀ n, 0 < S n) ∧
    0 ≤ W ∧ 0 ≤ Y ∧ 0 ≤ N ∧ 0 ≤ Z ∧ 0 ≤ D ∧ 0 < θ ∧ 0 ≤ J ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple),
      (∀ u, (M u).atlas = P) ∧
      (∀ u ∈ ball (0:Labels) d,
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer (R^8) (p+z)) u ∧
        (∀ n, ‖iteratedFDeriv ℝ n (forwardShift (R^8) p - id) u‖ ≤ S n * (R^8)^4) ∧
        (M u).NaturalSolution P s p u R K L H θ J B Z D W Y N (T u)) ∧
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,_,_,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    prescribed_spatial_metrics hc hC
  obtain ⟨ε,S,ep,sp,chart⟩ := uniform_coordinates (C:=C) hd
  refine ⟨d/2,min r (min 1 ε),K,L,H,θ,J,B,Z,D,W,Y,N,S,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,
    half_pos hd,lt_min rp (lt_min one_pos ep),hk,hl,?_⟩
  intro R hR p band
  obtain ⟨rr,ro,re⟩ := (by simpa only [lt_min_iff] using hR.2 : R < r ∧ R < 1 ∧ R < ε)
  have le := pow_le_of_le_one hR.1.le ro.le (by decide : (8:ℕ) ≠ 0)
  have ap := pow_pos hR.1 8
  have pn : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (band b).2)
  obtain ⟨fwd,coord⟩ := chart _ ⟨ap,le.trans_lt re⟩ p pn
  obtain ⟨s,M,P,atlas,info⟩ := fam R ⟨hR.1,rr⟩ p band
  let A := fun u => M (forwardShift (R^8) p u)
  have ex (u : Labels) : ∃ T, u ∈ ball (0:Labels) (d/2) →
      (A u).NaturalSolution P s p u R K L H θ J B Z D W Y N T := by
    by_cases hu : u ∈ ball (0:Labels) (d/2)
    case neg => exact ⟨id,fun he => (hu he).elim⟩
    have t := info _ (fwd u hu).1
    dsimp only at t
    rw [(fwd u hu).2.1,corrected_identity] at t
    obtain ⟨h,det,hn,_,_,_,sq,T,eq,stay,patches,cap,sol,sc,space,frame,met,ms,raw,cl,par,
      ori,ric,weak,ker,modes,per⟩ := t
    exact ⟨T,fun _ => ⟨per,h,det,hn,sq,eq,stay,patches,cap,sol,sc,space,frame,met,ms,raw,
      cl,par,ori,ric,weak,ker,modes⟩⟩
  choose T ht using ex
  refine ⟨s,A,P,T,fun _ => atlas _,fun u hu =>
    ⟨(fwd u hu).2.2.1,(fwd u hu).2.2.2,ht u hu⟩,?_⟩
  intro side
  have key := coord (measuredPeriods (R^8) p A T side) (by
    intro u hu
    funext b j
    exact ((ht u hu).1 b side j).2)
  exact ⟨key,fun u hu n => key.requested_rate ⟨ap,le.trans ro.le⟩ sp hu n⟩

end Ricci5.Kummer.Forms.IndependentMarking
