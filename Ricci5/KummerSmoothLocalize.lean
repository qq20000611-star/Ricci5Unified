import Ricci5.KummerWriteForm
import Ricci5.KummerHolderMollify
import Ricci5.KummerSchauderApproximation
import Ricci5.KummerGlobalWedgeIntegral
import Ricci5.KummerRadialCurlCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local Euclidean coefficients on a finite family of coordinate balls
are assembled into a single one-form using a smooth partition of unity. -/
noncomputable section
open Bundle Manifold Set Filter Topology Function Metric
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Concentration
namespace Localize

variable {y : Resolved}

/-- Recover a frame at any point in the image of the same chart. -/
private def atSource (F : SurfaceFrame y) (x : Resolved) (hx : x ∈ F.chart.source) :
    SurfaceFrame x := by
  let _ : Nonempty F.index.domain := ⟨F.parameter⟩
  let p := (F.index.source_rep hx).choose
  exact ⟨F.index,p,(F.index.source_rep hx).choose_spec⟩

open Classical in
def piece (F : SurfaceFrame y) (a : KummerFunction) (w : C2 → C2) : OneForm := fun x =>
  if hx : x ∈ F.chart.source then
    a x • (covMap (w (F.chart x))).comp (atSource F x hx).components.toContinuousLinearMap
  else 0

theorem piece_zero (F : SurfaceFrame y) (a : KummerFunction) (w : C2 → C2)
    {x : Resolved} (e : a x = 0) : piece F a w x = 0 := by
  unfold piece
  split
  · apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply,e]
    exact zero_smul ℝ (show ℂ from _)
  · rfl

theorem piece_eval (F : SurfaceFrame y) (a : KummerFunction) (w : C2 → C2)
    (p : F.index.domain) (v : SurfaceTangent (F.index.param p)) :
    piece F a w _ v = a (F.index.param p) •
      covPair (w p.val) ((F.index.atParam p).components v) := by
  let _ : Nonempty F.index.domain := ⟨F.parameter⟩
  have mem : F.index.param p ∈ F.chart.source := F.index.param_mem_source p
  have he : atSource F _ mem = F.index.atParam p := by
    have hp := F.index.param_embedding.injective (F.index.source_rep mem).choose_spec
    simp only [atSource,hp,ChartIndex.atParam]
  have hz : F.chart (F.index.param p) = p.val := F.index.chart_param p
  simp only [piece,dite_eq_left mem,he,hz,smul_apply,
    ContinuousLinearMap.comp_apply,covMap_apply,ContinuousLinearEquiv.coe_coe]

theorem piece_chart (F : SurfaceFrame y) (a : KummerFunction) (w : C2 → C2)
    (p : F.index.domain) :
    representative (piece F a w) F.index p.val = a (F.index.param p) • w p.val := by
  rw [representative_at]
  let G := F.index.atParam p
  apply Prod.ext
  · change piece F a w _ (G.components.symm (1,0)) = _
    rw [piece_eval,show F.index.atParam p = G from rfl,ContinuousLinearEquiv.apply_symm_apply]
    simp [covPair]
  · change piece F a w _ (G.components.symm (0,1)) = _
    rw [piece_eval,show F.index.atParam p = G from rfl,ContinuousLinearEquiv.apply_symm_apply]
    simp [covPair]

theorem piece_smooth (F : SurfaceFrame y) (a : KummerFunction) (w : C2 → C2)
    (sub : tsupport a ⊆ F.chart.source) (sm : ContDiff ℝ (⊤ : ℕ∞) w) :
    SmoothInCharts (piece F a w) := by
  let _ : Nonempty F.index.domain := ⟨F.parameter⟩
  intro i z hz
  let p : i.domain := ⟨z,hz⟩
  let _ : Nonempty i.domain := ⟨p⟩
  apply ContDiffAt.contDiffWithinAt
  by_cases hs : i.param p ∈ tsupport a
  · obtain ⟨q,hq⟩ := F.index.source_rep (sub hs)
    let G : SurfaceFrame (i.param p) := ⟨F.index,q,hq⟩
    apply RadialHodge.chart_regularity_transfer _ (i.atParam p) G
    change ContDiffAt ℝ (⊤ : ℕ∞) (representative (piece F a w) F.index) q.val
    have ht : q.val ∈ F.chart.target := by
      change q.val ∈ F.index.chart.target
      rw [F.index.chart_target]
      exact q.property
    have c : ContMDiffAt complexCoordinatesModel realModel (⊤ : ℕ∞) F.chart.symm q.val :=
      (realChart_symm_smooth F).contMDiffAt (F.chart.open_target.mem_nhds ht)
    have d := (a.contMDiff.contMDiffAt.comp q.val c).contDiffAt
    apply (d.smul sm.contDiffAt).congr_of_eventuallyEq
    filter_upwards [F.index.domain_open.mem_nhds q.property] with t h
    let r : F.index.domain := ⟨t,h⟩
    change representative (piece F a w) F.index r.val = a (F.index.chart.symm r.val) • w r.val
    rw [F.index.chart_symm_param,piece_chart]
  · have ht : z ∈ i.chart.target := by rw [i.chart_target]; exact hz
    have e := notMem_tsupport_iff_eventuallyEq.mp hs
    rw [← i.chart_symm_param p] at e
    apply (contDiffAt_const (c:=(0:C2))).congr_of_eventuallyEq
    filter_upwards [i.domain_open.mem_nhds hz,(i.chart.symm.continuousAt ht).eventually e] with t h ht'
    let r : i.domain := ⟨t,h⟩
    change a (i.chart.symm r.val) = 0 at ht'
    rw [i.chart_symm_param] at ht'
    rw [representative_at _ i r,piece_zero _ _ _ ht']
    rfl

/-- The local contribution converges after transport back to every actual
tangent space, including at the edge of its support. -/
theorem piece_tendsto (F : SurfaceFrame y) (a : KummerFunction) {u : OneForm}
    {W : ℕ → C2 → C2} {r : ℝ}
    (sub : tsupport a ⊆ F.chart.source ∩ F.chart ⁻¹' ball F.parameter.val r)
    (lim : TendstoUniformlyOn W (representative u F.index) atTop (closedBall F.parameter.val r))
    (x : Resolved) (v : SurfaceTangent x) :
    Tendsto (fun n => piece F a (W n) x v) atTop (𝓝 (a x • u x v)) := by
  let _ : Nonempty F.index.domain := ⟨F.parameter⟩
  by_cases hx : a x = 0
  · simp only [piece_zero _ _ _ hx,hx]
    simp
  have mem := sub (subset_tsupport _ (show x ∈ Function.support a from hx))
  obtain ⟨p,rfl⟩ := F.index.source_rep mem.1
  let G := F.index.atParam p
  have hp : p.val ∈ ball F.parameter.val r := by
    rw [← F.index.chart_param p]
    exact mem.2
  have h := lim.tendsto_at (ball_subset_closedBall hp)
  have c : Continuous (fun z : C2 => covPair z (G.components v)) := by
    unfold covPair
    fun_prop
  have e := (c.tendsto _).comp h
  have ev := chart_eval G (u _) (G.components v)
  rw [ContinuousLinearEquiv.symm_apply_apply,← representative_frame u G] at ev
  simp only [piece_eval]
  rw [← ev]
  exact tendsto_const_nhds.smul e

/-- Local Hölder regularity in the original affine and torus charts.
No uniform lower bound on their radii is imposed. -/
def LocallyHolder (u : OneForm) (α : ℝ) : Prop :=
  ∀ y : Resolved, ∃ (F : SurfaceFrame y) (R C B : ℝ), 0 < R ∧ 0 ≤ C ∧
    closedBall F.parameter.val R ⊆ F.index.domain ∧
    (∀ x ∈ closedBall F.parameter.val R, ‖representative u F.index x‖ ≤ B) ∧
    (∀ x ∈ closedBall F.parameter.val R, ∀ z ∈ closedBall F.parameter.val R,
      ‖representative u F.index x - representative u F.index z‖ ≤ C * dist x z ^ α)

/-- The partition, the charts and all bounds are selected once for the
whole sequence. The cutoffs are supported strictly inside the test balls. -/
structure Smoothing (u : OneForm) (α : ℝ) where
  s : Finset Resolved
  frame : ∀ i : s, SurfaceFrame i.val
  ρ : SmoothPartitionOfUnity s realModel Resolved
  r : s → ℝ
  C : s → ℝ
  B : s → ℝ
  V : s → ℕ → C2 → C2
  pos : ∀ i, 0 < r i
  nonneg : ∀ i, 0 ≤ C i
  domain : ∀ i, closedBall (frame i).parameter.val (r i) ⊆ (frame i).index.domain
  support : ∀ i, tsupport (ρ i) ⊆ (frame i).chart.source ∩
    (frame i).chart ⁻¹' ball (frame i).parameter.val (r i)
  smooth : ∀ i n, ContDiff ℝ (⊤ : ℕ∞) (V i n)
  bound : ∀ i n, ∀ x ∈ closedBall (frame i).parameter.val (r i), ‖V i n x‖ ≤ B i
  holder : ∀ i n, ∀ x ∈ closedBall (frame i).parameter.val (r i),
    ∀ z ∈ closedBall (frame i).parameter.val (r i),
      ‖V i n x - V i n z‖ ≤ C i * dist x z ^ α
  limit : ∀ i, TendstoUniformlyOn (V i) (representative u (frame i).index) atTop
    (closedBall (frame i).parameter.val (r i))

variable {u : OneForm} {α : ℝ}

theorem LocallyHolder.smoothing (h : LocallyHolder u α) (ha : 0 < α) :
    Nonempty (Smoothing u α) := by
  classical
  choose F R C B hr hc dom bd hold using h
  let U (y : Resolved) := (F y).chart.source ∩
    (F y).chart ⁻¹' ball (F y).parameter.val (R y / 2)
  have op (y) : IsOpen (U y) := (F y).chart.isOpen_inter_preimage isOpen_ball
  have cover : (Set.univ : Set Resolved) ⊆ ⋃ y, U y := by
    intro y _
    refine mem_iUnion.mpr ⟨y,(F y).in_source,?_⟩
    rw [mem_preimage,(F y).value]
    exact mem_ball_self (half_pos (hr y))
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U op cover
  have cov : (Set.univ : Set Resolved) ⊆ ⋃ i : s, U i := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (sub hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨ρ,hs⟩ := SmoothPartitionOfUnity.exists_isSubordinate realModel isClosed_univ
    (fun i : s => U i) (fun i => op i) cov
  choose V sm osc lim sup using fun i : s =>
    holder_mollify (half_lt_self (hr i)) ha (hc i) (hold i)
  exact ⟨⟨s,fun i => F i,ρ,fun i => R i / 2,fun i => C i,fun i => B i,V,
    fun i => half_pos (hr i),fun i => hc i,fun i =>
      (closedBall_subset_closedBall (half_lt_self (hr i)).le).trans (dom i),
    hs,sm,fun i => sup i (B i) (bd i),osc,lim⟩⟩

namespace Smoothing
variable (D : Smoothing u α)

def form (n : ℕ) : OneForm := ∑ i : D.s, piece (D.frame i) (D.ρ i) (D.V i n)

theorem smooth_form (n : ℕ) : SmoothInCharts (D.form n) := by
  change D.form n ∈ smoothFields
  exact smoothFields.sum_mem fun i _ =>
    piece_smooth _ _ _ (fun _ hx => (D.support i hx).1) (D.smooth i n)

theorem tendsto_form (x : Resolved) (v : SurfaceTangent x) :
    Tendsto (fun n => D.form n x v) atTop (𝓝 (u x v)) := by
  have eq : (∑ i : D.s, D.ρ i x • u x v) = u x v := by
    rw [← Finset.sum_smul]
    have e : (∑ i : D.s, D.ρ i x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using D.ρ.sum_eq_one (mem_univ x)
    rw [e,one_smul]
  have lim := tendsto_finsetSum Finset.univ (fun (i : D.s) _ =>
    piece_tendsto (D.frame i) (D.ρ i) (D.support i) (D.limit i) x v)
  rw [eq] at lim
  simpa only [form,Finset.sum_apply,sum_apply] using lim

/-- The smooth compactly supported tensor in the intrinsic metric
presentation of the rough equation. -/
def covector (P : BackgroundScale) (n : ℕ) : Covector P :=
  writeCovector P (D.smooth_form n)

theorem read_covector (P : BackgroundScale) (n : ℕ) :
    readForm (D.covector P n) = D.form n :=
  read_writeCovector P (D.smooth_form n)

theorem tendsto_covector (P : BackgroundScale) (x : Resolved) (v : SurfaceTangent x) :
    Tendsto (fun n => readForm (D.covector P n) x v) atTop (𝓝 (u x v)) := by
  simp only [D.read_covector]
  exact D.tendsto_form x v

end Smoothing

theorem LocallyHolder.approximate (h : LocallyHolder u α) (ha : 0 < α) :
    ∃ D : Smoothing u α, (∀ n, SmoothInCharts (D.form n)) ∧
      ∀ (x : Resolved) (v : SurfaceTangent x),
        Tendsto (fun n => D.form n x v) atTop (𝓝 (u x v)) := by
  obtain ⟨D⟩ := h.smoothing ha
  exact ⟨D,D.smooth_form,D.tendsto_form⟩

theorem LocallyHolder.approximate_covector (h : LocallyHolder u α) (ha : 0 < α)
    (P : BackgroundScale) :
    ∃ g : ℕ → Covector P, ∀ (x : Resolved) (v : SurfaceTangent x),
      Tendsto (fun n => readForm (g n) x v) atTop (𝓝 (u x v)) := by
  obtain ⟨D⟩ := h.smoothing ha
  exact ⟨D.covector P,D.tendsto_covector P⟩

end Localize
end Ricci5.Kummer.RealGeometry

