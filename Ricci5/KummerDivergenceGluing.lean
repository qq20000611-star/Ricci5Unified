import Ricci5.KummerFluxLocalization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The local formulas glue by duality against bumps supported in the overlap. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open RealCoordinates

theorem divIn_le (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V)
    {y : Resolved} (F G : SurfaceFrame y) : divIn V F y ≤ divIn V G y := by
  by_contra! h
  have hf := (divIn_smooth hV F F.in_source).continuousAt
  have hg := (divIn_smooth hV G G.in_source).continuousAt
  have hn : F.chart.source ∩ G.chart.source ∩ {z | divIn V G z < divIn V F z} ∈ 𝓝 y :=
    inter_mem (inter_mem (F.chart.open_source.mem_nhds F.in_source)
      (G.chart.open_source.mem_nhds G.in_source)) (hg.eventually_lt hf h)
  obtain ⟨U,sub,op,hy⟩ := mem_nhds_iff.mp hn
  obtain ⟨χ,h0,h1,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed realModel
    op.isClosed_compl (isClosed_singleton (x:=y))
    (disjoint_left.mpr fun z hn hz => hn ((mem_singleton_iff.mp hz).symm ▸ hy)) (n:=∞)
  let f : Resolved → ℝ := χ
  have hs : tsupport f ⊆ U := by
    intro z hz
    by_contra no
    exact (notMem_tsupport_iff_eventuallyEq.mpr (h0.filter_mono (nhds_le_nhdsSet
      (show z ∈ Uᶜ from no)))) hz
  have ey : f y = 1 := (h1.filter_mono (nhds_le_nhdsSet (mem_singleton y))).self_of_nhds
  obtain ⟨cf,zf⟩ := localized_divergence_stokes P hV χ.contMDiff F
    (fun _ hz => (sub (hs hz)).1.1) (fun _ _ => rfl : EqOn (divIn V F) _ _)
  obtain ⟨cg,zg⟩ := localized_divergence_stokes P hV χ.contMDiff G
    (fun _ hz => (sub (hs hz)).1.2) (fun _ _ => rfl : EqOn (divIn V G) _ _)
  let w := fun z => weightedDiv P f V (divIn V F) z - weightedDiv P f V (divIn V G) z
  have wc : Continuous w := cf.sub cg
  have wi : Integrable w flatMeasure := wc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have wz : (∫ z, w z ∂flatMeasure) = 0 := by
    unfold w
    rw [integral_sub
      (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),zf,zg,sub_zero]
  have eq (z) : w z = f z * (divIn V F z - divIn V G z) := by
    simp [w,weightedDiv,mul_sub]
  have nn (z) : 0 ≤ w z := by
    rw [eq]
    by_cases hz : z ∈ tsupport f
    · exact mul_nonneg (hχ z).1 (sub_nonneg.mpr (le_of_lt (sub (hs hz)).2))
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  have e := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg nn wi).mp wz) wc continuous_const
  have zy : w y = 0 := congrFun e y
  rw [eq,ey,one_mul] at zy
  exact (sub_pos.mpr h).ne' zy

theorem divIn_eq (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V)
    {y : Resolved} (F G : SurfaceFrame y) : divIn V F y = divIn V G y :=
  le_antisymm (divIn_le P hV F G) (divIn_le P hV G F)

def flatDivergence (P : BackgroundScale) (V : RealFlux) (y : Resolved) :=
  divIn V (P.frame y) y

theorem flatDivergence_spec (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V) :
    IsFlatDivergence V (flatDivergence P V) := by
  intro y F
  rw [flatDivergence,divIn_eq P hV _ F,divIn,F.value]

theorem flatDivergence_smooth (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V) :
    ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (flatDivergence P V) := by
  intro y
  let F := P.frame y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  apply (divIn_smooth hV F F.in_source).congr_of_eventuallyEq
  filter_upwards [F.chart.open_source.mem_nhds F.in_source] with z hz
  obtain ⟨p,hp⟩ := F.index.source_rep hz
  let G : SurfaceFrame z := ⟨F.index,p,hp⟩
  rw [flatDivergence_spec P hV G,divIn,show F.chart z = G.parameter.val from G.value]

end Ricci5.Kummer.Forms.IndependentMarking
