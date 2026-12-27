import Ricci5.KummerFirstOrderStrong

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Strong equations for the uncut one-form on the original coordinate patch. -/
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


def ChartH1On (w : ChartVector) (U : Set C2) : Prop :=
  (∀ j, MemLp (w j) 2 (windowHaar.restrict U)) ∧
  ∃ D : JetIndex → C2 → ℝ, ∀ d : JetIndex, MemLp (D d) 2 windowHaar ∧
    ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x => w d.2 x * fderiv ℝ φ x (tangentBasis d.1)) windowHaar ∧
      Integrable (fun x => D d x * φ x) windowHaar ∧
      (∫ x, w d.2 x * fderiv ℝ φ x (tangentBasis d.1) ∂windowHaar) =
        -(∫ x, D d x * φ x ∂windowHaar)

def ChartStrongOn (A : C2 → SystemMatrix) (w q : ChartVector) (V : Set C2) : Prop :=
  (∀ j, MemLp (w j) 2 (windowHaar.restrict V)) ∧
  ∃ D : JetIndex → C2 → ℝ,
    (∀ d : JetIndex, MemLp (D d) 2 windowHaar ∧
      ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        Integrable (fun x => w d.2 x * fderiv ℝ φ x (tangentBasis d.1)) windowHaar ∧
        Integrable (fun x => D d x * φ x) windowHaar ∧
        (∫ x, w d.2 x * fderiv ℝ φ x (tangentBasis d.1) ∂windowHaar) =
          -(∫ x, D d x * φ x ∂windowHaar)) ∧
    (∀ k, MemLp (chartStrongRow A w D k) 2 (windowHaar.restrict V)) ∧
    ∀ᵐ x ∂windowHaar, x ∈ V → ∀ k,
      jetAction (A x) (fun d => D d x) k +
        lowerJet (jetCoefficientDerivative A x) (valueAt w x) k = -q k x

theorem ChartStrongOn.h1 {A : C2 → SystemMatrix} {w q : ChartVector} {V : Set C2}
    (h : ChartStrongOn A w q V) : ChartH1On w V := by
  obtain ⟨m,D,hd,_⟩ := h
  exact ⟨m,D,hd⟩

theorem LocalSystemData.strong_near {A : C2 → SystemMatrix} {w q : ChartVector} {U : Set C2}
    {K : ℝ} (h : LocalSystemData A w q U K) {p : C2} (hp : p ∈ U) :
    ∃ V : Set C2, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ChartStrongOn A w q V := by
  obtain ⟨B,v,r,W,ctr,sub,ab,sys,near⟩ := h.localize hp
  obtain ⟨D,hd,mi,ae⟩ := sys.strong_jet
  have good : ∀ᶠ x in 𝓝 p, x ∈ W ∧ (∀ j, v j x = w j x) ∧ (∀ j, r j x = q j x) := by
    filter_upwards [sys.op.mem_nhds ctr,near] with x hx he
    exact ⟨hx,he⟩
  obtain ⟨V,inc,op,mem⟩ := mem_nhds_iff.mp good
  have eq (x) (hx : x ∈ V) (j) : v j x = w j x := (inc hx).2.1 j
  have rows (x) (hx : x ∈ V) (k) :
      chartStrongRow A w D k x = chartStrongRow B v D k x := by
    unfold chartStrongRow
    apply Finset.sum_congr rfl
    intro d _
    have ce : (fun z => A z k d) =ᶠ[𝓝 x] (fun z => B z k d) := by
      filter_upwards [sys.op.mem_nhds (inc hx).1] with z hz
      rw [ab hz]
    unfold chartProductDir
    rw [ce.fderiv_eq,ce.self_of_nhds,eq x hx]
  refine ⟨V,op,mem,fun x hx => sub (inc hx).1,?_,D,?_,?_,?_⟩
  · intro j
    have e : v j =ᵐ[windowHaar.restrict V] w j :=
      ae_restrict_of_forall_mem op.measurableSet (fun x hx => eq x hx j)
    exact (memLp_congr_ae e).mp ((sys.unknown j).1.restrict V)
  · intro d
    obtain ⟨md,ident⟩ := (hd d).1
    refine ⟨md,?_⟩
    intro φ hs hc ht
    have e : (fun x => w d.2 x * fderiv ℝ φ x (tangentBasis d.1)) =
        fun x => v d.2 x * fderiv ℝ φ x (tangentBasis d.1) := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [eq _ (ht hx)]
      simp [fderiv_of_notMem_tsupport ℝ hx]
    rw [e]
    exact ⟨(sys.unknown d.2).1.integrable_mul (chartDir_L2 hs hc _),
      md.integrable_mul (show MemLp φ 2 windowHaar from hs.continuous.memLp_of_hasCompactSupport hc),
      ident φ hs hc⟩
  · intro k
    have e : chartStrongRow A w D k =ᵐ[windowHaar.restrict V] chartStrongRow B v D k :=
      ae_restrict_of_forall_mem op.measurableSet (fun x hx => rows x hx k)
    exact (memLp_congr_ae e).mpr ((mi k).restrict V)
  · filter_upwards [ae] with x hx
    intro hv k
    rw [←chartStrongRow_split,rows x hv,hx k,(inc hv).2.2 k]

def StrongChartSystem (M : IndependentMarking) (g : GaugeMetric) (a : RealCovector)
    (f : Resolved → ℝ) (u : Resolved → Period) (c : ℝ) (v : Period) : Prop :=
  ∀ y, let F := M.atlas.frame y
       letI : Nonempty F.index.domain := ⟨F.parameter⟩
       ∃ (H : GaugeFrame) (V : Set C2), IsOpen V ∧ F.parameter.val ∈ V ∧
         V ⊆ M.chartPatch F.index ∧
         ChartStrongOn (M.firstOrderMatrix g H F.index) (chartComponents a F.index)
           (M.chartTestSource f u c v F.index) V

theorem chart_system_strong (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) {a : RealCovector}
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f)
    {u : Resolved → Period} (hu : SmoothRows u) {c : ℝ} {v : Period}
    (w : M.ChartSystem g a f u c v) : M.StrongChartSystem g a f u c v := by
  intro y F
  obtain ⟨H,U,K,ctr,sub,data⟩ := M.marked_local_system h g hf hu w y
  obtain ⟨V,op,mem,inc,st⟩ := data.strong_near ctr
  exact ⟨H,V,op,mem,inc.trans sub,st⟩

theorem augmented_strong_solve (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u) :
    ∃ a : RealCovector,
      M.WeakAugmented g a f u (M.scalarCoeff f) (harmonicCoeff p u) ∧
      M.ChartSystem g a f u (M.scalarCoeff f) (harmonicCoeff p u) ∧
      M.StrongChartSystem g a f u (M.scalarCoeff f) (harmonicCoeff p u) := by
  obtain ⟨a,wa,cs⟩ := M.weak_augmented_charts h hp g gap hf hu
  exact ⟨a,wa,cs,M.chart_system_strong h g hf hu cs⟩

end Ricci5.Kummer.Forms.IndependentMarking
