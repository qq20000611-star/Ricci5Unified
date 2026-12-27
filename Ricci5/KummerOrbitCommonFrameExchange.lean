import Ricci5.KummerOrbitCommonFrameCaps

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
local instance instCommonFrameExchangeTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Labels × C2 → E} {z : Labels × C2} {u : Labels} {x : C2}

theorem spaceDiff_full (h : ContDiffAt ℝ ∞ F z) (v : C2) :
    spaceDiff v F z = fderiv ℝ F z (0,v) := by
  have sy : HasFDerivAt (fun y => (z.1,y)) (ContinuousLinearMap.inr ℝ Labels C2) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact DFunLike.congr_fun ((h.differentiableAt (by simp)).hasFDerivAt.comp z.2 sy).fderiv v

theorem spaceDiff_reg (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w) (v : C2) :
    ContDiffAt ℝ ∞ (spaceDiff v F) z := by
  have a : ContDiffAt ℝ ∞ (fun w => fderiv ℝ F w (0,v)) z :=
    (h.self_of_nhds.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact a.congr_of_eventuallyEq (h.mono fun _ hw => spaceDiff_full hw v)

theorem spaceDiff_paramDiff (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w) (v : C2) (p : Labels) :
    spaceDiff v (paramDiff p F) z = paramDiff p (spaceDiff v F) z := by
  have df := ((h.self_of_nhds.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have a := df.clm_apply (hasFDerivAt_const ((p,0) : Labels × C2) z)
  have b := (df.clm_apply (hasFDerivAt_const ((0,v) : Labels × C2) z)).congr_of_eventuallyEq
    (show spaceDiff v F =ᶠ[𝓝 z] fun w => fderiv ℝ F w (0,v) from
      h.mono fun _ hw => spaceDiff_full hw v)
  rw [spaceDiff_full (F:=paramDiff p F) (relativeJet_smooth [p] h.self_of_nhds) v,paramDiff,b.fderiv]
  unfold paramDiff
  rw [a.fderiv]
  simpa using (h.self_of_nhds.isSymmSndFDerivAt (by simp)).eq (0,v) (p,0)

theorem spaceDiff_relative (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w) (v : C2) (l : List Labels) :
    spaceDiff v (relativeJet l F) =ᶠ[𝓝 z] relativeJet l (spaceDiff v F) := by
  induction l with
  | nil => exact EventuallyEq.rfl
  | cons p l ih =>
    filter_upwards [eventually_eventually_nhds.mpr h,eventually_eventually_nhds.mpr ih]
      with w hw he
    rw [relativeJet,relativeJet,spaceDiff_paramDiff (hw.mono fun _ hl => relativeJet_smooth l hl)]
    exact DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜:=ℝ) he) (p,0)

theorem spatial_label_eq (h : ∀ᶠ z in 𝓝 (u,x), ContDiffAt ℝ ∞ F z) (l : List Labels) (t : List C2) :
    labelJet l (fun a => jetList t (fun y => F (a,y)) x) u =
      jetList t (fun y => relativeJet l F (u,y)) x := by
  induction t generalizing F with
  | nil =>
    exact (relativeJet_slice l ((continuousAt_id.prodMk_nhds continuousAt_const).eventually h)).self_of_nhds.symm
  | cons v t ih =>
    have hv : ∀ᶠ z in 𝓝 (u,x), ContDiffAt ℝ ∞ (spaceDiff v F) z :=
      (eventually_eventually_nhds.mpr h).mono fun _ hz => spaceDiff_reg hz v
    have e : (fun y => spaceDiff v (relativeJet l F) (u,y)) =ᶠ[𝓝 x]
        fun y => relativeJet l (spaceDiff v F) (u,y) :=
      (continuousAt_const.prodMk_nhds continuousAt_id).eventually (spaceDiff_relative h v l)
    exact (ih hv).trans (jet_germ t e).self_of_nhds.symm


theorem jetList_param_regular (h : ∀ᶠ z in 𝓝 (u,x), ContDiffAt ℝ ∞ F z) (t : List C2) :
    ContDiffAt ℝ ∞ (fun a => jetList t (fun y => F (a,y)) x) u := by
  induction t generalizing F with
  | nil => exact h.self_of_nhds.comp (f:=fun a => (a,x)) u (contDiffAt_id.prodMk contDiffAt_const)
  | cons v t ih =>
    exact ih (F:=spaceDiff v F)
      ((eventually_eventually_nhds.mpr h).mono fun _ hz => spaceDiff_reg hz v)

def ChartJetControl (S : Set Labels) (f : Labels → C2 → E) (H : ℕ → ℕ → ℝ) : Prop :=
  ∀ u ∈ S, ∀ x ∈ ball (0:C2) (1/4), ContDiffAt ℝ ∞ (f u) x ∧
    ∀ n, ∀ t, Short t → t.length ≤ n →
      ContDiffAt ℝ ∞ (fun a => jetList t (f a) x) u ∧
      ∀ k, ‖iteratedFDeriv ℝ k (fun a => jetList t (f a) x) u‖ ≤ H k n

variable {S U : Set Labels} {f g : Labels → C2 → E} {H J : ℕ → ℕ → ℝ}

theorem chart_control (op : IsOpen S)
    (sm : ∀ u ∈ S, ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (uncurry f) (u,x))
    (bd : ∀ u ∈ S, ∀ k n : ℕ, ∀ l, ShortLabels l → l.length ≤ k →
      ∀ x ∈ closedBall (0:C2) (1/4),
      JetCap n (fun y => relativeJet l (uncurry f) (u,y)) x (H k n)) :
    ChartJetControl S f H := by
  intro u hu x hx
  have bx := modeDisk_sub (ball_subset_closedBall hx)
  have reg : ∀ᶠ z in 𝓝 (u,x), ContDiffAt ℝ ∞ (uncurry f) z := by
    filter_upwards [(op.prod isOpen_ball).mem_nhds
      (show (u,x) ∈ S ×ˢ modeBall from ⟨hu,bx⟩)] with z hz
    exact sm _ hz.1 _ hz.2
  refine ⟨reg.self_of_nhds.comp (f:=fun y => (u,y)) x (contDiffAt_const.prodMk contDiffAt_id),?_⟩
  intro n t sh le
  have h := jetList_param_regular reg t
  refine ⟨h,?_⟩
  intro k
  apply grid_frechet_bound h
  intro l sl len
  rw [spatial_label_eq reg l t]
  exact (bd u hu k n l sl len.le x (ball_subset_closedBall hx)).2 t sh le

theorem ChartJetControl.add (a : ChartJetControl S f H) (b : ChartJetControl S g J)
    (op : IsOpen S) : ChartJetControl S (f+g) (fun k n => H k n + J k n) := by
  intro u hu x hx
  refine ⟨(a u hu x hx).1.add (b u hu x hx).1,?_⟩
  intro n t sh le
  obtain ⟨p,h⟩ := (a u hu x hx).2 n t sh le
  obtain ⟨q,j⟩ := (b u hu x hx).2 n t sh le
  have e : (fun v => jetList t ((f+g) v) x) =ᶠ[𝓝 u]
      (fun v => jetList t (f v) x) + (fun v => jetList t (g v) x) := by
    filter_upwards [op.mem_nhds hu] with v hv
    exact jet_add t (a v hv x hx).1 (b v hv x hx).1
  refine ⟨(p.add q).congr_of_eventuallyEq e,?_⟩
  intro k
  rw [(e.iteratedFDeriv ℝ k).self_of_nhds,iteratedFDeriv_add_apply (p.of_le (by simp)) (q.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h k) (j k))

theorem ChartJetControl.comp (h : ChartJetControl S f H) {φ : Labels → Labels} {Z : ℕ → ℝ}
    (op : IsOpen U) (shift : ∀ a ∈ U, φ a ∈ S ∧ ContDiffAt ℝ ∞ φ a ∧
      ∀ k, ‖iteratedFDeriv ℝ k φ a‖ ≤ Z k) (eq : EqOn g (f ∘ φ) U) :
    ChartJetControl U g (fun k n => frechetCompCost Z (fun i => H i n) k) := by
  intro a ha x hx
  obtain ⟨m,p,b⟩ := shift a ha
  have er := eq.eventuallyEq_of_mem (op.mem_nhds ha)
  refine ⟨by rw [eq ha];exact (h _ m x hx).1,?_⟩
  intro n t sh le
  obtain ⟨c,bd⟩ := (h _ m x hx).2 n t sh le
  have e : (fun v => jetList t (g v) x) =ᶠ[𝓝 a] (fun v => jetList t (f v) x) ∘ φ :=
    er.mono fun _ hv => congrArg (fun w => jetList t w x) hv
  refine ⟨(c.comp a p).congr_of_eventuallyEq e,?_⟩
  intro k
  rw [(e.iteratedFDeriv ℝ k).self_of_nhds]
  exact frechet_comp_bound p c b bd k

end Ricci5.Kummer.Forms.IndependentMarking
