import Ricci5.KummerOrbitModeHarmonic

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
local instance instModeCompactTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set Labels} {K : Set C2} [CompactSpace K] {f : Labels × C2 → E}
    {g : Labels → C(↥K,E)}

omit [NormedSpace ℝ E] in
theorem mode_section_continuous (op : IsOpen S)
    (reg : ∀ u ∈ S, ∀ x ∈ K, ContinuousAt f (u,x))
    (eq : ∀ u ∈ S, ∀ x : K, g u x = f (u,x)) :
    ContinuousOn g S := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have bd : ∀ᶠ v in 𝓝 u, ∀ x ∈ K, dist (f (v,x)) (f (u,x)) < ε/2 := by
    apply uniform_compact_event (isCompact_iff_compactSpace.mpr inferInstance)
    intro x hx
    let l := 𝓝 u ×ˢ 𝓝 x
    have a : Tendsto Prod.fst l (𝓝 u) := tendsto_fst
    have b : Tendsto Prod.snd l (𝓝 x) := tendsto_snd
    have t := (reg u hu x hx).tendsto
    exact ((t.comp (a.prodMk_nhds b)).dist
      (t.comp (tendsto_const_nhds.prodMk_nhds b))).eventually
      (gt_mem_nhds (by simpa using half_pos ep))
  filter_upwards [op.mem_nhds hu,bd] with v hv hb
  apply lt_of_le_of_lt _ (half_lt_self ep)
  apply (ContinuousMap.dist_le (half_pos ep).le).mpr
  intro x
  rw [eq _ hv,eq _ hu]
  exact (hb x x.property).le



omit [NormedSpace ℝ E] in
theorem mode_section_exists
    (reg : ∀ u ∈ S, ∀ x ∈ K, ContinuousAt f (u,x)) :
    ∃ g : Labels → C(↥K,E), ∀ u ∈ S, ∀ x : K, g u x = f (u,x) := by
  have h (u) (hu : u ∈ S) : ∃ a : C(↥K,E), ∀ x : K, a x = f (u,x) := by
    refine ⟨⟨fun x => f (u,x),continuous_iff_continuousAt.mpr ?_⟩,fun _ => rfl⟩
    intro x
    exact (reg u hu x x.property).comp (f:=fun y : K => (u,y.val)) (continuousAt_const.prodMk_nhds continuousAt_subtype_val)
  choose! a ha using h
  exact ⟨a,ha⟩

theorem mode_section_slope (op : IsOpen S)
    (reg : ∀ u ∈ S, ∀ x ∈ K, ContDiffAt ℝ 1 f (u,x))
    (eq : ∀ u ∈ S, ∀ x : K, g u x = f (u,x))
    {u : Labels} (hu : u ∈ S) (p : Labels) (D : C(↥K,E))
    (d : ∀ x : K, D x = fderiv ℝ f (u,x) (p,0)) :
    Tendsto (fun z : Labels × ℝ => z.2⁻¹ • (g (z.1+z.2 • p)-g z.1))
      (𝓝 u ×ˢ stepFilter) (𝓝 D) := by
  let l := 𝓝 u ×ˢ stepFilter
  have a : Tendsto Prod.fst l (𝓝 u) := tendsto_fst
  have b : Tendsto Prod.snd l stepFilter := tendsto_snd
  have t : Tendsto (fun z : Labels × ℝ => z.1+z.2 • p) l (𝓝 u) := by
    simpa using a.add ((b.mono_right nhdsWithin_le_nhds).smul_const p)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have bd : ∀ᶠ z : Labels × ℝ in l, ∀ x ∈ K,
      dist (z.2⁻¹ • (f (z.1+z.2 • p,x)-f (z.1,x))) (fderiv ℝ f (u,x) (p,0)) < ε/2 := by
    apply uniform_compact_event (isCompact_iff_compactSpace.mpr inferInstance)
    intro x hx
    let L := l ×ˢ 𝓝 x
    have v : Tendsto Prod.fst L l := tendsto_fst
    have w : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
    have q := moving_quotient (reg u hu x hx) ((a.comp v).prodMk_nhds w) (b.comp v) p
    have c := ((reg u hu x hx).fderiv_right (m:=0) (by simp)).continuousAt
    have k := (c.clm_apply (continuousAt_const (y:=(p,(0:C2))))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds w)
    exact (q.dist k).eventually (gt_mem_nhds (by simpa using half_pos ep))
  filter_upwards [a (op.mem_nhds hu),t (op.mem_nhds hu),bd] with z hz hw hb
  apply lt_of_le_of_lt _ (half_lt_self ep)
  apply (ContinuousMap.dist_le (half_pos ep).le).mpr
  intro x
  rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,eq _ hw,eq _ hz,d]
  exact (hb x x.property).le


/-- Joint smoothness gives smooth dependence in the uniform norm on a
compact subchart, including at its boundary. -/
theorem mode_section_smooth (op : IsOpen S)
    (reg : ∀ u ∈ S, ∀ x ∈ K, ContDiffAt ℝ ∞ f (u,x))
    (eq : ∀ u ∈ S, ∀ x : K, g u x = f (u,x)) :
    ContDiffOn ℝ ∞ g S := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f g with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact mode_section_continuous op (fun _ hu _ hx => (reg _ hu _ hx).continuousAt) eq
  | succ n ih =>
    have line (p : Labels) :
        (∀ u ∈ S, Tendsto (fun z : Labels × ℝ => z.2⁻¹ • (g (z.1+z.2 • p)-g z.1))
          (𝓝 u ×ˢ stepFilter) (𝓝 (lineDeriv ℝ g u p))) ∧
        ContDiffOn ℝ n (fun u => lineDeriv ℝ g u p) S := by
      let F := fun z => fderiv ℝ f z (p,0)
      have r : ∀ u ∈ S, ∀ x ∈ K, ContDiffAt ℝ ∞ F (u,x) := fun _ hu _ hx =>
        ((reg _ hu _ hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
      obtain ⟨D,d⟩ := mode_section_exists (f:=F)
        (fun _ hu _ hx => (r _ hu _ hx).continuousAt)
      have q (u) (hu : u ∈ S) := mode_section_slope op
        (fun _ hv _ hx => (reg _ hv _ hx).of_le (by simp)) eq hu p (D u) (d u hu)
      have l (u) (hu : u ∈ S) : lineDeriv ℝ g u p = D u := by
        have h : HasLineDerivAt ℝ g (D u) u p := hasLineDerivAt_iff_tendsto_slope_zero.mpr
          ((q u hu).comp (tendsto_const_nhds.prodMk tendsto_id))
        exact h.lineDeriv
      exact ⟨fun u hu => by rw [l u hu]; exact q u hu,(ih r d).congr l⟩
    have df (u) (hu : u ∈ S) : DifferentiableAt ℝ g u := by
      apply line_differentiable _
        (fun p => (line p).2.continuousOn.continuousAt (op.mem_nhds hu))
      filter_upwards [op.mem_nhds hu] with y hy using fun p => (line p).1 y hy
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op]
    refine ⟨fun u hu => (df u hu).differentiableWithinAt,by simp,contDiffOn_clm_apply.mpr ?_⟩
    intro p
    exact (line p).2.congr fun u hu => (df u hu).lineDeriv_eq_fderiv.symm

end Ricci5.Kummer.Forms.IndependentMarking
