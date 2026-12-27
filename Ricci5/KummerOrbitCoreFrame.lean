import Ricci5.KummerOrbitCoreTensor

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

set_option synthInstance.maxHeartbeats 500000
local instance instCoreFrameTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst
variable {d D : ℝ}

def ScaleChart.bare (z : ScaleChart d D) := z.M.scaledFrame z.i z.o z.r z.t

def ScaleChart.coreForm (z : ScaleChart d D) (b : Tip) :=
  zoomTest (z.M.comparisonTest b) z.i z.o z.r z.t

def ScaleChart.InCore (z : ScaleChart d D) (b : Tip) (j : Bool) : Prop :=
  z.i = .cap b j ∧ (z.M.tip b).scale.S < modeShell ∧
    ∀ x ∈ modeBall, radiusSq (zoom z.o z.r z.t x) < (z.M.tip b).scale.S

theorem ScaleChart.bare_smooth (z : ScaleChart d D) (x : C2) :
    ContDiffAt ℝ ∞ z.bare x := z.M.scaledFrame_smooth _ _ _ _ _

theorem ScaleChart.bare_action (z : ScaleChart d D) :
    z.model = matrixAct z.A ∘ z.bare := by
  funext x j
  rw [model,approximateTriple,axis,←z.M.plane_value]
  simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
  rfl

theorem ScaleChart.bare_uniform (hd : 0 < d) (n : ℕ) :
    UniformJetSup (ScaleChart.bare (d:=d) (D:=D)) n := by
  obtain ⟨K,_,bd⟩ := ScaleChart.raw_bounds (D:=D) hd n
  intro r hr
  exact ⟨K^2,sq_nonneg _,fun b l sh hl x hx => pow_le_pow_left₀ (norm_nonneg _)
    (bd b x (closedBall_subset_ball hr.2 hx) l sh hl) 2⟩

theorem bare_cap_gram {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (b : Tip) (u : Bool) [Nonempty (ChartIndex.cap b u).domain]
    (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {x : C2} (hx : x ∈ M.zoomDomain (.cap b u) o r t)
    (hi : radiusSq (zoom o r t x) < (M.tip b).scale.S)
    (j k : Fin 3) :
    let B := M.scaledFrame (.cap b u) o r t x
    formPfCross (B j) (B k) / (2 * Complex.normSq (ChartIndex.cap b u).areaCoefficient) =
      (1:Mat) j k := by
  intro B
  let i := ChartIndex.cap b u
  let q : i.domain := ⟨zoom o r t x,i.chart_target ▸ hx.1⟩
  let F := i.atParam q
  let y := i.param q
  have act : y ∈ F.index.active M.atlas.S := mem_univ _
  have eq : 2 * formPfCross (B k) (B j) = M.wedgeDensity y j k := by
    have e : M.scaledRows i o r t x (B k) j = M.wedgeInFrame F j k := by
      simp only [B,scaledFrame,scaledRows,ContinuousLinearMap.comp_apply,liftTwo_inverse hr ht]
      exact M.marked_entry F act j k
    rw [show M.scaledRows i o r t = capSymbol ∘ M.scaledFrame i o r t from M.cap_scaled_symbol b u o hr ht] at e
    exact e.trans ((M.frame_sum h F act j k).trans (M.frame_sum h _ (M.atlas.frame_active y) j k).symm)
  have one : M.wedgeDensity y = 1 := by
    change M.wedgeDensity (chartParam b u q) = _
    rw [M.cap_wedge_formula h,capD,density_one_inner (M.tip b).scale.hS hi.le,raw_one]
  have ac : Complex.normSq (ChartIndex.cap b u).areaCoefficient = 1/4 := by
    cases u <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  rw [ac,cross_commute,←one,←eq]
  ring

theorem ScaleChart.InCore.region {z : ScaleChart d D} {b : Tip} {j : Bool}
    (h : z.InCore b j) {x : C2} (hx : x ∈ modeBall)
    {G : ℝ} (bd : ‖z.bare x‖ ≤ G) : z.bare x ∈ unitRegion G := by
  apply gram_region z.i _ bd
  have dom := z.active hx
  have k := h.2.2 x hx
  have eq := h.1
  rcases z with ⟨M,p,s,A,hm,det,hn,a,ha,strip,y,i,inst,o,r,t,e,rp,tp,dom',geom⟩
  change i = _ at eq
  subst i
  exact bare_cap_gram hm b j o rp tp dom k


theorem ScaleChart.InCore.reg {z : ScaleChart d D} {b : Tip} {j : Bool}
    (h : z.InCore b j) (x : C2) (hx : x ∈ modeBall) :
    ContDiffAt ℝ ∞ (z.coreForm b) x ∧ extDeriv (z.coreForm b) x = 0 ∧
      WedgeNormal (z.bare x) (z.coreForm b x) := by
  let U := z.M.comparisonTest b z.i
  have sm (y) : ContDiffAt ℝ ∞ U y ∧ extDeriv U y = 0 :=
    fixedTest_reg (collar_admissible h.2.1) b z.i y
  let f := zoom z.o z.r z.t
  have sf : ContDiffAt ℝ ∞ f x := (zoom_smooth _ _ _).contDiffAt
  refine ⟨(liftTwo z.r z.t).contDiff.contDiffAt.comp x ((sm _).1.comp x sf),?_,?_⟩
  · have e := extDeriv_pullback ((sm (f x)).1.differentiableAt (by simp)) sf (by simp)
    unfold f at e
    simp_rw [zoom_deriv] at e
    change extDeriv ((z.r*z.t)⁻¹ • (fun y => (U (f y)).compContinuousLinearMap
      (stretchMap z.r z.t))) x = 0
    rw [extDeriv_smul,e,(sm _).2]
    simp;right;ext v;rfl
  intro k
  rw [bare,scaledFrame,coreForm,zoomTest,cross_liftTwo z.rp z.tp,h.1]
  exact comparison_inner h.2.1 j (h.2.2 x hx) _

theorem ScaleChart.core_mass {z : ScaleChart d D} {b : Tip} {j : Bool}
    (eq : z.i = .cap b j) (V : GlobalModeForm) (ρ : ℝ) :
    (∫ x in closedBall (0:C2) ρ, ‖z.coreForm b x - z.site.read z.M (z.M.inAtlas V) x‖^2
      ∂windowHaar) = capGap z b j V ρ := by
  have f (x) : z.coreForm b x = liftTwo z.r z.t
      (fixedMode (collarMark (z.M.tip b)) b j (z.M.tip b).scale.a (zoom z.o z.r z.t x)) := by
    simp only [coreForm,zoomTest,comparisonTest,eq,fixedTest,ite_true]
  simp only [capGap,f]

end Ricci5.Kummer.Forms.IndependentMarking
