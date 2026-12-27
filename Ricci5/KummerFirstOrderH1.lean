import Ricci5.KummerFirstOrderStrongLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Local first weak derivatives of the uncut chart components, with the
original Haar measure and all sixteen derivative identities on one open set. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap


theorem LocalSystemData.h1_near {A : C2 → SystemMatrix} {w q : ChartVector} {U : Set C2}
    {K : ℝ} (h : LocalSystemData A w q U K) {p : C2} (hp : p ∈ U) :
    ∃ V : Set C2, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ChartH1On w V := by
  obtain ⟨V,op,mem,sub,st⟩ := h.strong_near hp
  exact ⟨V,op,mem,sub,st.h1⟩

def LocalChartH1 (M : IndependentMarking) (a : RealCovector) : Prop :=
  ∀ y, let F := M.atlas.frame y
       letI : Nonempty F.index.domain := ⟨F.parameter⟩
       ∃ V : Set C2, IsOpen V ∧ F.parameter.val ∈ V ∧ V ⊆ M.chartPatch F.index ∧
         ChartH1On (chartComponents a F.index) V

theorem chart_system_h1 (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) {a : RealCovector}
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f)
    {u : Resolved → Period} (hu : SmoothRows u) {c : ℝ} {v : Period}
    (w : M.ChartSystem g a f u c v) : M.LocalChartH1 a := by
  intro y F
  obtain ⟨_,U,K,ctr,sub,data⟩ := M.marked_local_system h g hf hu w y
  obtain ⟨V,op,mem,inc,h1⟩ := data.h1_near ctr
  exact ⟨V,op,mem,inc.trans sub,h1⟩

theorem weak_augmented_h1 (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u) :
    ∃ a : RealCovector,
      M.WeakAugmented g a f u (M.scalarCoeff f) (harmonicCoeff p u) ∧
      M.ChartSystem g a f u (M.scalarCoeff f) (harmonicCoeff p u) ∧ M.LocalChartH1 a := by
  obtain ⟨a,wa,cs⟩ := M.weak_augmented_charts h hp g gap hf hu
  exact ⟨a,wa,cs,M.chart_system_h1 h g hf hu cs⟩

end Ricci5.Kummer.Forms.IndependentMarking
