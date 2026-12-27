import Ricci5.KummerWeakRowPairing
import Ricci5.KummerAugmentedRange

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Global scalar probes whose differentials are a coframe on a neighborhood. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

theorem local_coordinate_probe {y : Resolved} (F : SurfaceFrame y) (w : ChartDual) :
    ∃ f : Resolved → ℝ, ScalarSmoothOnK3 f ∧
      ∀ᶠ x in 𝓝 F.parameter.val, fderiv ℝ (inCoordinates F f) x = w := by
  obtain ⟨χ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed realModel
    F.chart.open_source.isClosed_compl (isClosed_singleton (x:=y))
    (disjoint_left.mpr fun z hn hz => hn ((mem_singleton_iff.mp hz).symm ▸ F.in_source)) (n:=∞)
  let f (z : Resolved) := χ z * w (F.chart z)
  refine ⟨f,?_,?_⟩
  · intro z
    by_cases hz : z ∈ F.chart.source
    · have hc := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds hz)
      exact (χ.contMDiff z).mul (w.contDiff.contDiffAt.contMDiffAt.comp z hc)
    apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet hz)] with x hx
    simp [f,hx]
  have e : inCoordinates F f =ᶠ[𝓝 F.parameter.val] w := by
    have h : ∀ᶠ z in 𝓝 (F.chart.symm F.parameter.val), χ z = 1 := by
      rw [frame_inverse_parameter]
      exact h1.filter_mono (nhds_le_nhdsSet (mem_singleton y))
    have ht := frame_parameter_mem_target F
    filter_upwards [(F.chart.symm.continuousAt ht).eventually h,
      F.chart.open_target.mem_nhds ht] with x hx hv
    simp [inCoordinates,f,hx,F.chart.right_inv hv]
  filter_upwards [e.eventuallyEq_nhds] with x hx
  rw [hx.fderiv_eq,w.fderiv]


abbrev GaugeVector := Fin 4 → ℝ
abbrev GaugeFrame := Fin 4 → Probe
abbrev GaugeMetric := SmoothRiemannianMetric realModel Resolved

def gaugeCombination (P : BackgroundScale) (H : GaugeFrame) (x : GaugeVector) :
    RealCovector := fun y => ∑ k, x k • scalarDifferential P (H k).val y

theorem gauge_frame_exists (P : BackgroundScale) (y : Resolved) :
    ∃ H : GaugeFrame, Function.Injective H ∧
      (∀ x : GaugeVector, x ≠ 0 → gaugeCombination P H x y ≠ 0) ∧
      ∀ᶠ z in 𝓝 y, ∀ r : Probe, ∃ x : GaugeVector,
        scalarDifferential P r.val z = gaugeCombination P H x z := by
  let F := P.frame y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let w (k : Fin 4) : ChartDual := (tangentBasis.coord k).toContinuousLinearMap
  choose f hf df using fun k => local_coordinate_probe F (w k)
  let H : GaugeFrame := fun k => ⟨f k,hf k⟩
  have loc : ∀ᶠ z in 𝓝 y, ∃ G : SurfaceFrame z, ∀ k v,
      scalarDifferential P (H k).val z ((realFrame G).symm v) = tangentBasis.repr v k := by
    have ct : Tendsto F.chart (𝓝 y) (𝓝 F.parameter.val) := by
      rw [←F.value]
      exact F.chart.continuousAt F.in_source
    filter_upwards [F.chart.open_source.mem_nhds F.in_source,
      ct.eventually (eventually_all.mpr df)] with z hz ht
    obtain ⟨q,hq⟩ := F.index.source_rep hz
    let G : SurfaceFrame z := ⟨F.index,q,hq⟩
    refine ⟨G,?_⟩
    intro k v
    have e := ht k
    rw [show F.chart z = G.parameter.val from G.value] at e
    have d : covChart (scalarDifferential P (H k).val) G.index G.parameter.val = w k :=
      (scalarDifferential_eval P (hf k) G).trans e
    rw [←covChart_eval,d]
    rfl
  obtain ⟨G,ev⟩ := loc.self_of_nhds
  refine ⟨H,?_,?_,?_⟩
  · intro i j hij
    by_contra n
    have e := ev i (tangentBasis i)
    rw [hij,ev] at e
    simp [Ne.symm n] at e
  · intro x nx hz
    apply nx
    funext k
    have e := DFunLike.congr_fun hz ((realFrame G).symm (tangentBasis k))
    simp [gaugeCombination,_root_.sum_apply,ev,Finsupp.single_apply] at e
    exact e
  · filter_upwards [loc] with z hz
    obtain ⟨J,hJ⟩ := hz
    intro r
    let a := scalarDifferential P r.val z
    refine ⟨fun i => a ((realFrame J).symm (tangentBasis i)),?_⟩
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := (realFrame J).symm.surjective v
    have e := congrArg (fun b : C2 => a ((realFrame J).symm b)) (tangentBasis.sum_repr u)
    simp only [map_sum,map_smul,smul_eq_mul] at e
    simp only [gaugeCombination,_root_.sum_apply,smul_apply,hJ,smul_eq_mul]
    exact e.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

def gaugeB (M : IndependentMarking) (g : GaugeMetric) (r j : Probe) (y : Resolved) :=
  scalarDifferential M.atlas r.val y (M.dualFlux g (scalarDifferential M.atlas j.val) y)

theorem gauge_symm (M : IndependentMarking) (g : GaugeMetric) (a b : RealCovector)
    (y : Resolved) : a y (M.dualFlux g b y) = b y (M.dualFlux g a y) := by
  rw [dualFlux,dualFlux,cutFlux,cutFlux,map_smul,map_smul,
    ←raisedCovector_pair g a,←raisedCovector_pair g b,g.symm]

theorem gaugeB_cont (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (r j : Probe) :
    Continuous (M.gaugeB g r j) := by
  let V := M.dualFlux g (scalarDifferential M.atlas j.val)
  have hv : SmoothFlux V := M.dualFlux_smooth h g (scalarDifferential_smooth _ j.property)
  let d := flatDivergence M.atlas V
  have hd : IsFlatDivergence V d := flatDivergence_spec M.atlas hv
  have ce := divergence_continuous (cutFlux_smooth hv r.property)
    (cutFlux_product M.atlas hv hd r.property)
  have e : M.gaugeB g r j =
      fun y => weightedDiv M.atlas r.val V d y - r.val y * d y := by
    funext y
    simp only [weightedDiv,add_sub_cancel_right]
    rfl
  rw [e]
  exact ce.sub (r.property.continuous.mul (flatDivergence_smooth M.atlas hv).continuous)

end Ricci5.Kummer.Forms.IndependentMarking
