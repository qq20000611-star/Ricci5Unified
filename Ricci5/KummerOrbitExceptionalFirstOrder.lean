import Ricci5.KummerOrbitExceptionalSobolev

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
open QuatCalc
open scoped Matrix.Norms.Operator

def SobolevModes (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (g : GaugeMetric) : Prop :=
  ∃ X : Tip → Resolved → Two, (∀ b, M.WeakRepresentative A u g b (X b)) ∧
    ∀ y, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ) (Γ : C2 → Connection),
      i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧ closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
      let Ω := fun b => M.zoomField i o r t (M.projectedField A u b (X b))
      let B := fun z j => M.localTriple A u i o r t j z
      (∀ b, InteriorOrder 1 0 (1/2) (Ω b)) ∧
      (∀ S, IsCompact S → S ⊆ ball (0:C2) (1/2) → WeakModeSystem S B Γ Ω) ∧
      ∀ b (W : C2 → Two), Ω b =ᵐ[windowHaar.restrict (ball (0:C2) (1/2))] W →
        ContDiffOn ℝ 2 W (ball (0:C2) (1/2)) →
        ∀ x ∈ ball (0:C2) (1/2), Mode.KernelAt B Γ W x

theorem WeakModeAtlas.sobolev {g : GaugeMetric} (atlas : M.WeakModeAtlas A u g) :
    M.SobolevModes A u g := by
  obtain ⟨X,rep,charts⟩ := atlas
  refine ⟨X,rep,?_⟩
  intro y
  obtain ⟨i,inst,o,r,t,Γ,ey,hr,ht,dom,sys⟩ := charts y
  refine ⟨i,inst,o,r,t,Γ,ey,hr,ht,dom,?_,fun S hk sub => (sys S hk sub).2,?_⟩
  · intro b d hd L
    obtain ⟨ρ,dρ,ρh⟩ := exists_between hd.2
    have s := (sys _ (isCompact_closedBall 0 ρ) (closedBall_subset_ball ρh)).2
    exact s.order_one b d ⟨hd.1,dρ⟩ L
  · intro b W eq sm x hx
    obtain ⟨ρ,dρ,ρh⟩ := exists_between (mem_ball.mp hx)
    have inc := closedBall_subset_ball (x:=(0:C2)) ρh
    have s := (sys _ (isCompact_closedBall _ _) inc).2
    exact s.kernel b (ae_restrict_of_ae_restrict_of_subset inc eq)
      (fun z hz => sm.contDiffAt (isOpen_ball.mem_nhds (inc hz)))
      (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (isOpen_ball.mem_nhds (mem_ball.mpr dρ)) ball_subset_closedBall))

theorem prescribed_sobolev_modes {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
          (M u).SobolevModes A seq (RealGeometry.smoothMetric P) ∧
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_weak_modes hc hC
  refine ⟨d,r,K,L,H,hp,hd,rp,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨s,N,P,atlas,info⟩ := fam R hR p band
  refine ⟨s,N,P,atlas,?_⟩
  intro z hz
  obtain ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,per⟩ := info z hz
  exact ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,
    (sol.weak_atlas h det ric weak).sobolev,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
