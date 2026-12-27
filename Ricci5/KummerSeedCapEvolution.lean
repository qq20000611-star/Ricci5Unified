import Ricci5.KummerCapMaterialMetric
import Ricci5.KummerCometricSystem
import Ricci5.KummerSeedLocalTime

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Weak Dirichlet evolution for the genuinely varying material cometric on
the prescribed Fourier cap, on a positive interval contained in physical time. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Bundle Manifold
open scoped ContDiff Manifold
namespace Ricci5.Kummer.MovingDisk
open RealGeometry CircleHeat DifferentialGeometry Ricci5.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
variable {ι : Type} [Fintype ι]

def materialConnection (b : Tip) {A : Circle → Cut} (hA : SmoothCut A) {B : ℝ × Circle → Cut}
    (sm : SmoothTimeCut B) (g : ℝ → SmoothRiemannianMetric axialModel (AxialPatch b)) (D : RealTimeInterval) :
    MetricConnectionFamilyOn (I:=𝓡∂ 5) (M:=AxialTruncation b A hA) D where
  metric := materialMetric b hA sm g
  connection t := leviCivitaConnectionOfMetric (materialMetric b hA sm g t)
  metricCompatible t := leviCivitaConnectionOfMetric_isMetricCompatible (materialMetric b hA sm g t.val)

theorem seed_cap_evolution (m : ℕ) (b : Tip) (g : SmoothRiemannianMetric axialModel (AxialPatch b)) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ t₀∈Ioo (-h) 0,
      ∃ (B : ℝ × Circle → Cut) (sm : SmoothTimeCut B) (D : RealTimeInterval),
        (0:ℝ)∈D.regular ∧ (∀ t∈D.carrier, ∀ z, (B (t,z)).val=circleCut m lam (t₀+t,z)) ∧
        let q := materialMetric b (sm.slice 0) sm (fun _ => g)
        ∀ lower : ι → ι → DriftPotentialData (q 0) D, DirichletEvolutionOn D q lower := by
  obtain ⟨h,hh,small⟩ := seed_local_time m
  refine ⟨h,hh,?_⟩
  filter_upwards [small] with lam hl
  intro t₀ ht₀
  obtain ⟨B,sm,germ⟩ := hl t₀ ht₀
  obtain ⟨ε,pos,agree⟩ := Metric.eventually_nhds_iff.mp germ
  let inside : (0:ℝ)∈Ioo (-ε) ε := ⟨neg_lt_zero.mpr pos,pos⟩
  let D := RealTimeInterval.openInterval (-ε) ε 0 inside
  refine ⟨B,sm,D,inside,fun t ht => ?_,?_⟩
  · have mem : t∈Ioo (-ε) ε := ht
    exact agree (by simpa [Real.dist_eq,abs_lt] using mem)
  · intro q lower
    let G := materialConnection b (sm.slice 0) sm (fun _ => g) D
    have smoothG : MetricFamilySmoothOn D G.metric :=
      materialMetric_family b (sm.slice 0) sm D (fun _ => g)
        ((g.contMDiff.comp contMDiff_snd).contMDiffOn)
    exact coupled_evolving_cometric (G:=G) smoothG inside lower

end Ricci5.Kummer.MovingDisk
