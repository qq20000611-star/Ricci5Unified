import Ricci5.KummerB1Augmentation
import Ricci5.KummerGlobalCovectorStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A vector flux expressed relative to the fixed canonical volume.
The Jacobian between two such coordinate systems is constant. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open RealCoordinates

abbrev RealFlux := (y : Resolved) → TangentSpace realModel y

open Classical in
def fluxChart (V : RealFlux) (i : ChartIndex) (k : Fin 4) (x : C2) : ℝ :=
  if h : x ∈ i.domain then
    let p : i.domain := ⟨x,h⟩
    tangentBasis.repr (realFrame (i.atParam p) (V (i.param p))) k
  else 0

theorem flux_eval (V : RealFlux) {y : Resolved} (F : SurfaceFrame y) (k : Fin 4) :
    fluxChart V F.index k F.parameter.val = tangentBasis.repr (realFrame F (V y)) k := by
  obtain ⟨i,p,rfl⟩ := F
  simp only [fluxChart,dite_eq_left p.property]
  rfl

def SmoothFlux (V : RealFlux) : Prop :=
  ∀ {y : Resolved} (F : SurfaceFrame y) (k : Fin 4),
    ContDiffAt ℝ ∞ (fluxChart V F.index k) F.parameter.val

def chartDiv (b : Fin 4 → C2 → ℝ) (x : C2) :=
  ∑ k, fderiv ℝ (b k) x (tangentBasis k)

/-- Classical divergence in every chart. No integral constraint is imposed. -/
def IsFlatDivergence (V : RealFlux) (d : Resolved → ℝ) : Prop :=
  ∀ {y : Resolved} (F : SurfaceFrame y), d y = chartDiv (fluxChart V F.index) F.parameter.val

def fluxTest (P : BackgroundScale) (f : Resolved → ℝ) (V : RealFlux) (y : Resolved) :=
  let F := P.frame y
  fderiv ℝ (inCoordinates F f) F.parameter.val (realFrame F (V y))

theorem fluxTest_frame (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (V : RealFlux) {y : Resolved} (G : SurfaceFrame y) :
    fluxTest P f V y = fderiv ℝ (inCoordinates G f) G.parameter.val (realFrame G (V y)) := by
  let F := P.frame y
  let T := G.chart ∘ F.chart.symm
  have ht := (chart_change_hol F G).differentiableAt (by simp)
  have hg := (smooth_inCoordinates hf G).differentiableAt (by simp)
  rw [←transition_value F G] at hg
  change fderiv ℝ (inCoordinates F f) F.parameter.val (realFrame F (V y)) = _
  rw [(change_coordinates F G f).fderiv_eq,fderiv_comp _ hg (ht.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply,ht.fderiv_restrictScalars ℝ,transition_value F G,
    realFrame_change F G]
  rfl

def weightedDiv (P : BackgroundScale) (f : Resolved → ℝ) (V : RealFlux)
    (d : Resolved → ℝ) (y : Resolved) := fluxTest P f V y + f y * d y

def cutFlux (V : RealFlux) (f : Resolved → ℝ) : RealFlux := fun y => f y • V y

theorem cutFlux_eval (V : RealFlux) (f : Resolved → ℝ) (i : ChartIndex)
    [Nonempty i.domain] (k : Fin 4) (x : C2) :
    fluxChart (cutFlux V f) i k x = f (i.chart.symm x) * fluxChart V i k x := by
  by_cases hx : x ∈ i.domain
  · let p : i.domain := ⟨x,hx⟩
    rw [show i.chart.symm x = i.param p from i.chart_symm_param p]
    simp [fluxChart,hx,cutFlux,p]
  simp [fluxChart,hx]

theorem cutFlux_smooth {V : RealFlux} (hV : SmoothFlux V) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) : SmoothFlux (cutFlux V f) := by
  intro y F k
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  rw [show fluxChart (cutFlux V f) F.index k = inCoordinates F f * fluxChart V F.index k from
    funext (cutFlux_eval V f F.index k)]
  exact (smooth_inCoordinates hf F).mul (hV F k)

theorem cutFlux_product_at (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V)
    {d : Resolved → ℝ} {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) {y : Resolved} (F : SurfaceFrame y)
    (hd : d y = chartDiv (fluxChart V F.index) F.parameter.val) :
    weightedDiv P f V d y = chartDiv (fluxChart (cutFlux V f) F.index) F.parameter.val := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let D := fderiv ℝ (inCoordinates F f) F.parameter.val
  have split : D (realFrame F (V y)) =
      ∑ k, fluxChart V F.index k F.parameter.val * D (tangentBasis k) := by
    have h := congrArg D (tangentBasis.sum_repr (realFrame F (V y)))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    simp_rw [flux_eval]
    exact h.symm
  rw [weightedDiv,fluxTest_frame P hf V F,hd]
  unfold chartDiv
  rw [split,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show fluxChart (cutFlux V f) F.index k = inCoordinates F f * fluxChart V F.index k from
    funext (cutFlux_eval V f F.index k), fderiv_mul ((smooth_inCoordinates hf F).differentiableAt (by simp))
      ((hV F k).differentiableAt (by simp))]
  simp [D,inCoordinates,frame_inverse_parameter,add_comm]


theorem cutFlux_product (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V)
    {d : Resolved → ℝ} (hd : IsFlatDivergence V d) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) :
    IsFlatDivergence (cutFlux V f) (weightedDiv P f V d) := by
  intro y F
  exact cutFlux_product_at P hV hf F (hd F)

def divIn (V : RealFlux) {y : Resolved} (F : SurfaceFrame y) (z : Resolved) :=
  chartDiv (fluxChart V F.index) (F.chart z)

theorem divIn_smooth {V : RealFlux} (hV : SmoothFlux V) {y : Resolved}
    (F : SurfaceFrame y) {z : Resolved} (hz : z ∈ F.chart.source) :
    ContMDiffAt realModel 𝓘(ℝ,ℝ) ∞ (divIn V F) z := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  obtain ⟨p,hp⟩ := F.index.source_rep hz
  let G : SurfaceFrame z := ⟨F.index,p,hp⟩
  have h : ContDiffAt ℝ ∞ (chartDiv (fluxChart V F.index)) (F.chart z) := by
    rw [show F.chart z = G.parameter.val from G.value]
    apply ContDiffAt.sum
    intro k _
    exact ((hV G k).fderiv_right (by simp)).clm_apply contDiffAt_const
  exact h.contMDiffAt.comp z ((realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds hz))

theorem divergence_continuous {V : RealFlux} (hV : SmoothFlux V)
    {d : Resolved → ℝ} (hd : IsFlatDivergence V d) : Continuous d := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨F⟩ := surfaceFrame_nonempty y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have h : ContinuousAt (chartDiv (fluxChart V F.index)) (F.chart y) := by
    rw [F.value]
    unfold ContinuousAt chartDiv
    apply tendsto_finsetSum
    intro k _
    have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ (fluxChart V F.index k)) F.parameter.val :=
      (hV F k).fderiv_right (by simp)
    exact h₁.continuousAt.clm_apply continuousAt_const
  apply (h.comp (F.chart.continuousAt F.in_source)).congr
  filter_upwards [F.chart.open_source.mem_nhds F.in_source] with z hz
  obtain ⟨p,hp⟩ := F.index.source_rep hz
  let G : SurfaceFrame z := ⟨F.index,p,hp⟩
  have e : F.chart z = G.parameter.val := G.value
  rw [hd G,comp_apply,e]

theorem weightedDiv_off (P : BackgroundScale) (V : RealFlux) (d : Resolved → ℝ)
    {f : Resolved → ℝ} {y : Resolved} (hy : y ∉ tsupport f) : weightedDiv P f V d y = 0 := by
  let F := P.frame y
  have h : f =ᶠ[𝓝 (F.chart.symm F.parameter.val)] 0 := by
    rw [frame_inverse_parameter]; exact notMem_tsupport_iff_eventuallyEq.mp hy
  have g : inCoordinates F f =ᶠ[𝓝 F.parameter.val] fun _ => (0:ℝ) :=
    h.comp_tendsto (F.chart.symm.continuousAt (frame_parameter_mem_target F)).tendsto
  change fderiv ℝ (inCoordinates F f) F.parameter.val (realFrame F (V y)) + f y * d y = 0
  rw [g.fderiv_eq,image_eq_zero_of_notMem_tsupport hy]
  simp

end Ricci5.Kummer.Forms.IndependentMarking
