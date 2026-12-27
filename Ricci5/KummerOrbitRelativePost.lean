import Ricci5.KummerOrbitMixedOrders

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
local instance instRelativePostTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {δ : ι → ℝ} {u : ι → Labels} {U X : ι → Labels × C2 → E}

def liftParam (v : Labels) (f : Labels × C2 → E) (z : Labels × C2) :=
  (f z,paramDiff v f z)

theorem relative_append (l : List Labels) (v : Labels) (f : Labels × C2 → E) :
    relativeJet (l ++ [v]) f = relativeJet l (paramDiff v f) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,relativeJet,ih]

theorem relative_prod_germ (l : List Labels) {f g : Labels × C2 → E} {z : Labels × C2}
    (sf : ContDiffAt ℝ ∞ f z) (sg : ContDiffAt ℝ ∞ g z) :
    relativeJet l (fun w => (f w,g w)) =ᶠ[𝓝 z]
      fun w => (relativeJet l f w,relativeJet l g w) := by
  induction l with
  | nil => exact EventuallyEq.rfl
  | cons v l ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih,
      ((relativeJet_smooth l sf).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      ((relativeJet_smooth l sg).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with w eq h k
    simp only [relativeJet,paramDiff,EventuallyEq.fderiv_eq (𝕜:=ℝ) eq,
      ((h.differentiableAt (by simp)).hasFDerivAt.prodMk
        (k.differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl

structure ParamBounds (δ : ι → ℝ) (u : ι → Labels) (U : ι → Labels × C2 → E) : Prop where
  reg : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (U i) (u i,x)
  cap : ∀ k : ℕ, ∀ l : ι → List Labels, (∀ i, ShortLabels (l i)) →
    (∀ i, (l i).length ≤ k) →
    InteriorList δ (fun i x => relativeJet (l i) (U i) (u i,x))

theorem ParamBounds.lift (h : ParamBounds δ u U) (p : ∀ i, 0 < δ i)
    {v : ι → Labels} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ParamBounds δ u (fun i => liftParam (v i) (U i)) := by
  constructor
  · intro i x hx
    exact (h.reg i x hx).prodMk (relativeJet_smooth [v i] (h.reg i x hx))
  intro k l hs hl
  have t := h.cap (k+1) (fun i => l i ++ [v i]) (by
    intro i w hw
    rcases List.mem_append.mp hw with a|a
    · exact hs i w a
    rw [List.mem_singleton.mp a]
    exact hv i) (fun i => by simpa using hl i)
  have sm (i : ι) (x : C2) (hx : x ∈ modeBall) (r : List Labels) :
      ContDiffAt ℝ ∞ (fun y => relativeJet r (U i) (u i,y)) x :=
    (relativeJet_smooth r (h.reg i x hx)).comp (f:=fun y => (u i,y)) x
      (contDiffAt_const.prodMk contDiffAt_id)
  have pair := (h.cap k l hs hl).pair t p (fun i x hx => sm i x hx _) (fun i x hx => sm i x hx _)
  intro r hr n
  obtain ⟨B,bp,bd⟩ := pair r hr n
  refine ⟨B,bp,?_⟩
  intro i w hw len x hx
  have a := h.reg i x (closedBall_subset_ball hr.2 hx)
  have eq := relative_prod_germ (l i) a (relativeJet_smooth [v i] a)
  have e := eq.comp_tendsto (show Tendsto (fun y : C2 => (u i,y)) (𝓝 x) (𝓝 (u i,x)) from
    tendsto_const_nhds.prodMk_nhds tendsto_id)
  have b := bd i w hw len x hx
  simp only [relative_append] at b
  exact (congrArg norm (jet_germ w e).self_of_nhds).le.trans b


def PostRange (Ω : Set E) (u : ι → Labels) (U X : ι → Labels × C2 → E) :=
  ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧
    ∀ i x, x ∈ closedBall (0:C2) r → U i (u i,x) ∈ K ∧ U i (u i,x) + X i (u i,x) ∈ K

variable {Ω : Set E}

theorem PostRange.lift [FiniteDimensional ℝ E] (h : PostRange Ω u U X)
    (wu : ParamBounds (fun _ => 1) u U) (wx : ParamBounds δ u X)
    (up : ∀ i, δ i ≤ 1) {v : ι → Labels} (hv : ∀ i, ‖v i‖ ≤ 1) :
    PostRange (Ω ×ˢ (univ : Set E)) u (fun i => liftParam (v i) (U i))
      (fun i => liftParam (v i) (X i)) := by
  intro r hr
  have hs : ∀ i, ShortLabels [v i] := fun i w hw => List.mem_singleton.mp hw ▸ hv i
  obtain ⟨K,hk,sub,mem⟩ := h r hr
  obtain ⟨A,ap,ha⟩ := wu.cap 1 _ hs (fun _ => le_rfl) r hr 0
  obtain ⟨B,bp,hb⟩ := wx.cap 1 _ hs (fun _ => le_rfl) r hr 0
  refine ⟨K ×ˢ closedBall (0:E) (A+B),hk.prod (isCompact_closedBall _ _),
    fun _ m => ⟨sub m.1,mem_univ _⟩,?_⟩
  intro i x hx
  obtain ⟨m,t⟩ := mem i x hx
  have av : ‖paramDiff (v i) (U i) (u i,x)‖ ≤ A := by
    simpa [jetList,relativeJet] using ha i [] (by simp [Short]) le_rfl x hx
  have ay : ‖paramDiff (v i) (X i) (u i,x)‖ ≤ B := (hb i [] (by simp [Short]) le_rfl x hx).trans
    (mul_le_of_le_one_right bp (up i))
  exact ⟨⟨m,mem_closedBall_zero_iff.mpr (av.trans (le_add_of_nonneg_right bp))⟩,
    ⟨t,mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add av ay))⟩⟩

def relativeGap (Φ : E → F) (f g : Labels × C2 → E) := Φ ∘ (f + g) - Φ ∘ f

theorem relativeGap_lift {Φ : E → F} {f g : Labels × C2 → E} {z : Labels × C2}
    (a : ContDiffAt ℝ ∞ f z) (b : ContDiffAt ℝ ∞ g z)
    (p : ContDiffAt ℝ ∞ Φ (f z)) (q : ContDiffAt ℝ ∞ Φ (f z + g z)) (v : Labels) :
    paramDiff v (relativeGap Φ f g) =ᶠ[𝓝 z]
      relativeGap (tangentPost Φ) (liftParam v f) (liftParam v g) := by
  have ev {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup G] [NormedSpace ℝ G] {x : D} {h : D → G} (s : ContDiffAt ℝ ∞ h x) :
      ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h y :=
    ((s.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ t => t.differentiableAt (by simp)
  filter_upwards [ev a,ev b,a.continuousAt.eventually (ev p),
    (a.add b).continuousAt.eventually (ev q)] with w h k r s
  exact DFunLike.congr_fun ((s.hasFDerivAt.comp w (h.hasFDerivAt.add k.hasFDerivAt)).sub
    (r.hasFDerivAt.comp w h.hasFDerivAt)).fderiv (v,0)


theorem weighted_relative_post [FiniteDimensional ℝ E] (a : ι → ℝ) (y : ι → Resolved)
    (he : ∀ i, δ i = errorSize (a i) / physicalWeight (a i) (y i))
    (p : ∀ i, 0 < δ i) (up : ∀ i, δ i ≤ 1)
    {Φ : E → F} (sm : ∀ x ∈ Ω, ContDiffAt ℝ ∞ Φ x)
    (wu : ParamBounds (fun _ => 1) u U) (wx : ParamBounds δ u X)
    (mem : PostRange Ω u U X) (k : ℕ) (l : ι → List Labels)
    (hs : ∀ i, ShortLabels (l i)) (hl : ∀ i, (l i).length = k) :
    ∃ L : ℕ → ℝ, (∀ n, 0 ≤ L n) ∧ ∀ i,
      WeightedSpatialOrders (fun x => relativeJet (l i) (relativeGap Φ (U i) (X i)) (u i,x))
        L (a i) (y i) := by
  induction k generalizing E l with
  | zero =>
    have h := weighted_local_post (U:=fun i x => U i (u i,x)) (X:=fun i x => X i (u i,x))
      sm p up mem
      (fun i x hx => (wx.reg i x hx).comp (f:=fun y => (u i,y)) x
        (contDiffAt_const.prodMk contDiffAt_id))
      (fun i x hx => (wu.reg i x hx).comp (f:=fun y => (u i,y)) x
        (contDiffAt_const.prodMk contDiffAt_id))
      (wu.cap 0 (fun _ => []) (by simp [ShortLabels]) (fun _ => le_rfl))
      (wx.cap 0 (fun _ => []) (by simp [ShortLabels]) (fun _ => le_rfl))
    have ez : l = fun _ => [] := funext fun i => List.length_eq_zero_iff.mp (hl i)
    rw [ez]
    apply interior_constants a y
    rw [←funext he]
    exact h (1/4) (by constructor <;> norm_num)
  | succ k ih =>
    have split (i) : ∃ t v, l i = t ++ [v] := by
      have e := hl i
      cases h : (l i).reverse with
      | nil => simp [List.reverse_eq_nil_iff.mp h] at e
      | cons v t => exact ⟨t.reverse,v,by simpa using congrArg List.reverse h⟩
    choose t v eq using split
    have hv (i) : ‖v i‖ ≤ 1 := hs i _ (by rw [eq];simp)
    have ht (i) : ShortLabels (t i) := fun w hw => hs i w (by rw [eq];simp [hw])
    have len (i) : (t i).length = k := by simpa [eq i] using hl i
    have st : ∀ x ∈ Ω ×ˢ (univ : Set E), ContDiffAt ℝ ∞ (tangentPost Φ) x :=
      fun x hx => (((sm x.1 hx.1).fderiv_right (m:=∞) (by simp)).comp x contDiffAt_fst).clm_apply
        contDiffAt_snd
    obtain ⟨L,lp,bd⟩ := ih st (wu.lift (fun _ => one_pos) hv) (wx.lift p hv)
      (mem.lift wu wx up hv) t ht len
    refine ⟨L,lp,fun i => (bd i).local_congr ?_⟩
    intro x hx
    obtain ⟨r,lo,hi⟩ := exists_between (show dist x 0 < 1/2 from hx)
    obtain ⟨_,_,sub,z⟩ := mem r ⟨dist_nonneg.trans_lt lo,hi⟩
    obtain ⟨m,n⟩ := z i x (mem_closedBall.mpr lo.le)
    rw [eq i,relative_append]
    exact (relativeJet_germ (t i) (relativeGap_lift (wu.reg i x hx) (wx.reg i x hx)
      (sm _ (sub m)) (sm _ (sub n)) (v i))).self_of_nhds

end Ricci5.Kummer.Forms.IndependentMarking
