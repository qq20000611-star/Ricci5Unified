import Ricci5.KummerOrbitGridSpatial
import Ricci5.KummerOrbitCommonFrameExchange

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
local instance instCommonFrameGridTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set Labels}
    {f : Labels → C2 → E} {u : Labels} {x : C2} {l : List ModeIncrement}

theorem ModeGrid.space_reg (g : ModeGrid S l u) (sm : ∀ a ∈ S, ContDiffAt ℝ ∞ (f a) x) :
    ContDiffAt ℝ ∞ (modeDelta l f u) x := by
  induction l generalizing S f with
  | nil => exact sm u g.base
  | cons w l ih =>
    exact ih (S:=w.domain S) (f:=w.diff f) g fun _ ha =>
      ((sm _ ha.2).sub (sm _ ha.1)).const_smul w.t⁻¹

theorem ModeGrid.space_jet (g : ModeGrid S l u) (sm : ∀ a ∈ S, ContDiffAt ℝ ∞ (f a) x)
    (t : List C2) :
    jetList t (modeDelta l f u) x = modeDelta l (fun a => jetList t (f a) x) u := by
  induction l generalizing S f with
  | nil => rfl
  | cons w l ih =>
    have h (a) (ha : a ∈ w.domain S) : ContDiffAt ℝ ∞ (w.diff f a) x :=
      ((sm _ ha.2).sub (sm _ ha.1)).const_smul w.t⁻¹
    rw [modeDelta,modeDelta,ih (S:=w.domain S) g h]
    apply ModeGrid.congr (S:=w.domain S) g
    intro a ha
    let L := w.t⁻¹ • ContinuousLinearMap.id ℝ E
    have d : ContDiffAt ℝ ∞ (f (w.move a) - f a) x := (sm _ ha.2).sub (sm _ ha.1)
    change jetList t (L ∘ (f (w.move a) - f a)) x = _
    rw [jet_linear t L d,jet_sub_finite (n:=t.length) ((sm _ ha.2).of_le (by simp))
      ((sm _ ha.1).of_le (by simp)) t le_rfl]
    rfl

variable {H : ℕ → ℕ → ℝ}

theorem ChartJetControl.delta (h : ChartJetControl S f H)
    (op : IsOpen S) (cv : Convex ℝ S) (grid : ModeGrid S l u)
    (hx : x ∈ ball (0:C2) (1/4)) (n : ℕ) (t : List C2) (sh : Short t) (le : t.length ≤ n) :
    ‖jetList t (modeDelta l f u) x‖ ≤ H l.length n := by
  rw [grid.space_jet (fun a ha => (h a ha x hx).1)]
  have a (v) (hv : v ∈ S) := (h v hv x hx).2 n t sh le
  apply modeDelta_bound op cv (fun v hv => (a v hv).1.contDiffWithinAt)
    ((norm_nonneg _).trans ((a u grid.base).2 l.length)) grid
  intro v hv p hp eq
  exact (grid_label_bound (a v hv).1 hp).trans (by rw [eq];exact (a v hv).2 _)

theorem chart_grid_jets {ι : Type} {F : ι → Labels → C2 → ChartTriple}
    (op : IsOpen S) (cv : Convex ℝ S) (bd : ∀ i, ChartJetControl S (F i) H) (n : ℕ) :
    GridJets (fun _ => S) (fun i a => F i a ∘ modeContraction) n := by
  intro j _ l u len g k
  simp only [modeDelta_contract]
  have reg (i) (x) (hx : x ∈ modeBall) :
      ContDiffAt ℝ ∞ (modeDelta (l i) (F i) (u i)) (modeContraction x) :=
    (g i).space_reg fun a ha => (bd i a ha _ (modeContraction_inside hx)).1
  apply UniformJetSup.compact _ (fun i x hx =>
    ((reg i x hx).comp x modeContraction_smooth.contDiffAt).contDiffWithinAt)
  intro r hr
  refine ⟨H j k ^ 2,sq_nonneg _,?_⟩
  intro i t sh le x hx
  have m : x ∈ modeBall := closedBall_subset_ball hr.2 hx
  rw [modeContraction,jet_zoom_at t 0 x (1/8) (reg i x m),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1/8:ℝ)^t.length)]
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans
  rw [← len i]
  exact (bd i).delta op cv (g i) (modeContraction_inside m) k t sh le


theorem ChartJetControl.normalize {δ : ℝ} (op : IsOpen S) (dp : 0 < δ)
    (h : ChartJetControl S f (fun k n => H k n * δ)) :
    ChartJetControl S (fun a => δ⁻¹ • f a) H := by
  intro a ha x hx
  refine ⟨(h a ha x hx).1.const_smul δ⁻¹,?_⟩
  intro n t sh le
  obtain ⟨sm,bd⟩ := (h a ha x hx).2 n t sh le
  let L := δ⁻¹ • ContinuousLinearMap.id ℝ E
  have e (v) (hv : v ∈ S) : jetList t (δ⁻¹ • f v) x = δ⁻¹ • jetList t (f v) x :=
    jet_linear t L (h v hv x hx).1
  have eq : (fun v => jetList t (δ⁻¹ • f v) x) =ᶠ[𝓝 a] δ⁻¹ • (fun v => jetList t (f v) x) := by
    filter_upwards [op.mem_nhds ha] with v hv
    exact e v hv
  refine ⟨(sm.const_smul δ⁻¹).congr_of_eventuallyEq eq,?_⟩
  intro k
  rw [(eq.iteratedFDeriv ℝ k).self_of_nhds,iteratedFDeriv_const_smul_apply (sm.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),inv_mul_le_iff₀ dp,mul_comm]
  exact bd k

def frameJetCost (Z : ℕ → ℝ) (G E : ℕ → ℕ → ℝ) (k n : ℕ) :=
  frechetCompCost Z (fun i => G i n + E i n) k

variable {c C R θ : ℝ} {e : ScaleParameters} {G D : ℕ → ℕ → ℝ}
    {Z : ℕ → ℝ} {p : Labels} {P : BackgroundScale} {s : Labels → ModeSlice P R}
    {z : ScaleChart (relativeFloor c) (shiftFactor c C)}

theorem MarkedScaleData.frame_control (h : MarkedScaleData e c Z p s S)
    (op : IsOpen S) (hm : z.M.atlas = P) (dp : ∀ i j, 0 ≤ D i j)
    (caps : ∀ {σ M T}, NaturalScaleData e R p P σ M T →
      z.small ∧ CommonFrameCaps M (scaleNormalizer R p) T (e.domain c) z.site z.weight G D) :
    ChartJetControl S (z.site.familyFrame s) (frameJetCost Z G D) ∧
    ChartJetControl S (fun a => z.weight⁻¹ • z.site.correction (s a).seq)
      (fun k n => frechetCompCost Z (fun i => D i n) k) := by
  obtain ⟨σ,M,T,nat,reg⟩ := h
  obtain ⟨small,bd⟩ := caps nat
  let B := fun v x => z.site.background M (scaleNormalizer R p) (v,x)
  let X := fun v => solutionField T v z.site
  have act : CommonSite M (closedBall 0 (e.d/4)) z.site := by
    intro v _
    have a := z.active
    unfold ModeSite.active zoomDomain activeChart at a ⊢
    rw [hm] at a
    rwa [nat.atlas v]
  have bg : ChartJetControl (e.domain c) B G := by
    refine chart_control (f:=B) (H:=G) isOpen_ball ?_ (fun v hv k n l sh le x hx => (bd v hv k n l sh le x hx).1)
    intro v hv x _
    have a := (lt_min_iff.mp (mem_ball_zero_iff.mp hv)).1
    have b := e.dp
    exact (nat.model v (mem_ball_zero_iff.mpr (by linarith)) z.i z.o z.r z.t x).2
  have sm (v) (hv : v ∈ e.domain c) (x) (hx : x ∈ modeBall) :
      ContDiffAt ℝ ∞ (uncurry X) (v,x) := by
    have a := (lt_min_iff.mp (mem_ball_zero_iff.mp hv)).1
    exact (nat.smooth z.site act).1.contDiffAt ((spatialDomain_open _).mem_nhds
      (show (v,x) ∈ spatialDomain (e.d/4/2) from ⟨mem_ball_zero_iff.mpr (by linarith),hx⟩))
  have cx : ChartJetControl (e.domain c) X D :=
    chart_control isOpen_ball sm fun v hv k n l sh le x hx =>
      (bd v hv k n l sh le x hx).2.mono (mul_le_of_le_one_right (dp k n) (z.weight_le_one small))
  have cw : ChartJetControl (e.domain c) X (fun k n => D k n * z.weight) :=
    chart_control isOpen_ball sm fun v hv k n l sh le x hx => (bd v hv k n l sh le x hx).2
  have shift (a) (ha : a ∈ S) : preimageShift (R^8) p a ∈ e.domain c ∧
      ContDiffAt ℝ ∞ (preimageShift (R^8) p) a ∧
      ∀ k, ‖iteratedFDeriv ℝ k (preimageShift (R^8) p) a‖ ≤ Z k :=
    ⟨(reg a ha).1,(reg a ha).2.1,(reg a ha).2.2.1⟩
  constructor
  · apply (bg.add cx isOpen_ball).comp op shift
    intro a ha
    obtain ⟨_,_,_,em,ea,eq⟩ := reg a ha
    unfold ModeSite.familyFrame
    rw [em,ea,eq]
    rfl
  · apply (cw.normalize isOpen_ball z.weight_pos).comp op shift
    intro a ha
    dsimp only [Function.comp_apply]
    rw [(reg a ha).2.2.2.2.2]
    rfl

end Ricci5.Kummer.Forms.IndependentMarking
