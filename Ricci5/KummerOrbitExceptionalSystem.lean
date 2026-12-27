import Ricci5.KummerOrbitExceptionalClassical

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
  {a K q D H : ℝ} {V : WedgeTest}

open QuatCalc

theorem capSymbol_zero_iff (B : ChartTriple) (U : Two) :
    capSymbol B U = 0 ↔ WedgeNormal B U := by
  constructor
  · intro e j
    have t : 2 * formPfCross U (B j) = 0 := congrFun e j
    rw [cross_commute]
    exact (mul_eq_zero.mp t).resolve_left two_ne_zero
  · intro e
    funext j
    change 2 * formPfCross U (B j) = 0
    rw [cross_commute,e j,mul_zero]

theorem capSymbol_negative {B : ChartTriple} (h : UnitWedge B) : negativeKernel (capSymbol B) := by
  intro U eq ne
  have e := normalPart_fixed ((capSymbol_zero_iff B U).mp eq)
  exact e ▸ normalPart_negative h U (e.symm ▸ ne)

structure WeakModeSystem (S : Set C2) (B : C2 → ChartTriple) (Γ : C2 → Connection)
    (Ω : Tip → C2 → Two) : Prop where
  compact : IsCompact S
  flat : ∀ x ∈ S, Mode.RicciFlatAt B Γ x
  regular : ∀ x ∈ S, ContDiffAt ℝ 2 (fun z => capSymbol (B z)) x
  elliptic : ∀ x ∈ S, negativeKernel (capSymbol (B x))
  closed : ∀ b, WeakPatch S (Ω b)
  homogeneous : ∀ b, ∀ x ∈ S, capSymbol (B x) (Ω b x) = 0

theorem WeakModeSystem.kernel {S : Set C2} {B : C2 → ChartTriple} {Γ : C2 → Connection}
    {Ω : Tip → C2 → Two} (sys : WeakModeSystem S B Γ Ω) (b : Tip) {W : C2 → Two}
    (eq : Ω b =ᵐ[windowHaar.restrict S] W) (sm : ∀ x ∈ S, ContDiffAt ℝ 2 W x)
    {x : C2} (hx : x ∈ interior S) : Mode.KernelAt B Γ W x :=
  (sys.closed b).kernel_of_regular sys.compact (fun z hz => (sys.flat z hz).data)
    (fun z hz => (capSymbol_zero_iff _ _).mp (sys.homogeneous b z hz)) eq sm hx

def WeakModeAtlas (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (g : GaugeMetric) : Prop :=
  ∃ X : Tip → Resolved → Two, (∀ b, M.WeakRepresentative A u g b (X b)) ∧
    ∀ y, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ) (Γ : C2 → Connection),
      i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧ closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
      ∀ S : Set C2, IsCompact S → S ⊆ ball (0:C2) (1/2) →
      (∀ b, WeakPatch S (M.zoomField i o r t (M.representativeField b (X b)))) ∧
      WeakModeSystem S (fun z j => M.localTriple A u i o r t j z) Γ
        (fun b => M.zoomField i o r t (M.projectedField A u b (X b)))

theorem PointwiseSolution.weak_atlas (sol : M.PointwiseSolution A a K q D H u)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s) (det : M.densityClose)
    (ric : M.RicciFlatAtlas A u) {g : GaugeMetric} (weak : M.WeakModes A u g) :
    M.WeakModeAtlas A u g := by
  obtain ⟨X,rep,_⟩ := weak
  refine ⟨X,rep,?_⟩
  intro y
  obtain ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,flat⟩ := ric y
  refine ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,?_⟩
  intro S hk sub
  have active : S ⊆ M.zoomDomain i o r t := sub.trans
    (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom))
  have cf (x) (hx : x ∈ S) := flat x (sub hx)
  refine ⟨fun b => (rep b).local_closed h det hr ht hk active,
    hk,cf,?_,fun x hx => capSymbol_negative (cf x hx).data.patch.unit,
    fun b => (rep b).local_projected sol h det hr ht hk active (fun x hx => (cf x hx).data.closed),?_⟩
  · intro x hx
    have cb : ContDiffAt ℝ 2 (fun z j => M.localTriple A u i o r t j z) x :=
      contDiffAt_pi.mpr (fun j => ((cf x hx).data.closed j).1)
    let _ := two_finite
    have pfsm {Y : ChartTriple → Two} (hy : ContDiff ℝ 2 Y) :
        ContDiff ℝ 2 (fun z => formPf (Y z)) := by
      have e (i j : Fin 4) : ContDiff ℝ 2 (fun z => Y z ![oriented i,oriented j]) :=
        (ContinuousAlternatingMap.apply ℝ C2 ℝ ![oriented i,oriented j]).contDiff.comp hy
      exact (((e 0 1).mul (e 2 3)).sub ((e 0 2).mul (e 1 3))).add ((e 0 3).mul (e 1 2))
    have cs : ContDiff ℝ 2 capSymbol := by
      apply contDiff_clm_apply_iff.mpr
      intro U
      apply contDiff_pi.mpr
      intro j
      have c : ContDiff ℝ 2 (fun B : ChartTriple => B j) := contDiff_apply ℝ Two j
      exact (contDiff_const (c:=(2:ℝ))).mul (((pfsm ((contDiff_const (c:=U)).add c)).sub
        (contDiff_const (c:=formPf U))).sub (pfsm c))
    exact cs.contDiffAt.comp x cb
  · intro b x hx
    rw [sol.zoom_projected hr ht (active hx),capSymbol_zero_iff]
    exact normalPart_orth (cf x hx).data.patch.unit _

end Ricci5.Kummer.Forms.IndependentMarking
