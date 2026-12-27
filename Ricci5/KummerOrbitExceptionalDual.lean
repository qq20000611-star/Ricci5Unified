import Ricci5.KummerOrbitExceptionalProbe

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
  {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm} {B : WedgeTest}

theorem ClosedProbe.period_integrable (h : M.ClosedProbe B) (b : Tip) :
    Integrable (restrictionDensity B b false) := by
  obtain ⟨f,g,hf,cf,hg,cg,fg⟩ := plane_partition
  have j := (M.cap_partition b false (h.1.north b)
    (fun x hx => h.local_closed (.cap b false) ⟨x,hx⟩)
    (fun x hx => h.local_closed (.cap b true) ⟨x,hx⟩)
    hf.continuous cf hg.continuous cg fg (t:=0) (by norm_num)).1
  let U := B (.cap b false)
  let G := M.capDensity b false (fibrePull U 0)
  have ig : Integrable G ((volume : Measure ℂ).prod volume) := by
    rw [Measure.isAddLeftInvariant_eq_smul ((volume : Measure ℂ).prod volume) windowHaar]
    exact j.smul_measure_nnreal
  let m := fibreMass (M.exceptionalSeed b (.cap b false)) 0
  have ne : m ≠ 0 := by
    intro hm
    have e := M.fibreFactor_eq b
    unfold fibreFactor at e
    unfold m at hm
    rw [hm,mul_zero] at e
    norm_num at e
  have r (z : ℂ) : (∫ w : ℂ, G (z,w)) = boltTrace U z * m := by
    simp only [G,capDensity,fibrePull_zero_cross,integral_const_mul]
    exact congrArg (boltTrace U z * ·) (M.exceptional_vertical_mass b false z)
  apply (ig.integral_prod_left.mul_const m⁻¹).congr
  filter_upwards with z
  rw [r,mul_inv_cancel_right₀ ne]
  rfl

theorem GlobalModeData.probe_local (d : M.GlobalModeData A u g X P Q) (h : M.RegularTest B) :
    M.LocalModeField (M.atFrame B) := by
  intro y
  obtain ⟨s,Γ,F,hy,k,_⟩ := d.atlas y
  refine ⟨s,hy,k.active,zoomTest B s.i s.o s.r s.t,?_,?_⟩
  · intro x hx
    let p : s.i.domain := ⟨zoom s.o s.r s.t x,s.i.chart_target ▸ (k.active hx).1⟩
    have a : ContinuousAt (B s.i) (zoom s.o s.r s.t x) := (h.smooth (s.i.atParam p)).continuousAt
    exact ((liftTwo s.r s.t).continuous.continuousAt.comp
      (a.comp (zoom_smooth s.o s.r s.t).continuous.continuousAt)).continuousWithinAt
  · exact ae_restrict_of_forall_mem measurableSet_ball fun _ hx => zoomField_test (k.active hx) h

/-- The integration characterization of the class −PD[E_b]/2 on the resolution. -/
def ExceptionalDual (M : IndependentMarking) (b : Tip) (Ω : GlobalModeForm) : Prop :=
  ∀ B : WedgeTest, M.ClosedProbe B →
    Integrable (restrictionDensity B b false) ∧
    M.representsPair (M.inAtlas Ω) (M.atFrame B) ((-1/2) * ∫ z, restrictionDensity B b false z)

theorem GlobalModeData.exceptional_dual (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (b : Tip) : M.ExceptionalDual b (P b) := by
  intro B hb
  refine ⟨hb.period_integrable b,?_⟩
  have i := hb.seed_dual b
  have j := (d.weak b).vanish sol h det (d.probe_local hb.1) hb.stokes
  have e : M.modePairing (M.inAtlas (P b)) (M.atFrame B) =ᵐ[flatMeasure]
      M.modePairing (M.atFrame B) (M.seedField b) + M.modePairing (M.atFrame B) (X b) := by
    filter_upwards [(d.full b).in_frame] with y hy
    rw [modePairing,hy]
    change framePair _ (M.seedField b y + X b y) _ = _ + _
    rw [framePair_add,framePair_swap _ (M.seedField b y),framePair_swap _ (X b y)]
    rfl
  exact ⟨(i.1.add j.1).congr e.symm,by rw [integral_congr_ae e,integral_add' i.1 j.1,i.2,j.2,add_zero]⟩

open scoped Matrix.Norms.Operator
theorem prescribed_dual_modes {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
            (M u).PeriodModes A seq Pp Q (relativePeriod a p u) ∧
            ∀ b, (M u).ExceptionalDual b (Pp b)) ∧
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_period_modes hc hC
  refine ⟨d,r,K,L,H,hp,hd,rp,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨s,N,P,atlas,info⟩ := fam R hR p band
  refine ⟨s,N,P,atlas,?_⟩
  intro z hz
  obtain ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,ker,⟨X,Pp,Q,dg,pm⟩,per⟩ := info z hz
  exact ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,
    ker,⟨X,Pp,Q,dg,pm,dg.exceptional_dual sol h det⟩,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
