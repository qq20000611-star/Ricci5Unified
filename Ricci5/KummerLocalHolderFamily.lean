import Ricci5.KummerSmoothLocalize
import Ricci5.LocalHolderCalculus

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform local Hölder control for the entire sequence assembled from
local smooth approximations. The bounds are transported through changes
of frame, multiplication by the partition functions, and finite sums. -/
noncomputable section
open Bundle Manifold Set Filter Topology Function Metric
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry.Localize
open CanonicalForm CapMetric FibreWeight HodgeAffine Concentration

section
variable {X F G H : Type*} [PseudoMetricSpace X]
  [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
  {α : ℝ} {p : X} {f : ℕ → X → F} {g : ℕ → X → G}

/-- A uniform bound and two-point estimate in a common neighbourhood. -/
def UniformHolderNear (α : ℝ) (f : ℕ → X → F) (p : X) : Prop :=
  ∃ U ∈ 𝓝 p, ∃ B C : ℝ, 0 ≤ C ∧ (∀ n, ∀ x ∈ U, ‖f n x‖ ≤ B) ∧
    ∀ n, ∀ x ∈ U, ∀ y ∈ U, dist (f n x) (f n y) ≤ C * dist x y ^ α

namespace UniformHolderNear

theorem congr {v : ℕ → X → F} (hf : UniformHolderNear α f p)
    (e : ∀ᶠ x in 𝓝 p, ∀ n, v n x = f n x) : UniformHolderNear α v p := by
  obtain ⟨U,hU,B,C,hc,b,d⟩ := hf
  refine ⟨U ∩ {x | ∀ n, v n x = f n x},inter_mem hU e,B,C,hc,?_,?_⟩
  · intro n x hx
    rw [hx.2 n]
    exact b n x hx.1
  · intro n x hx y hy
    rw [hx.2 n,hy.2 n]
    exact d n x hx.1 y hy.1

theorem prod (hf : UniformHolderNear α f p) (hg : UniformHolderNear α g p) :
    UniformHolderNear α (fun n x => (f n x,g n x)) p := by
  obtain ⟨U,hU,B,C,hc,b,d⟩ := hf
  obtain ⟨V,hV,D,K,hk,e,t⟩ := hg
  refine ⟨U ∩ V,inter_mem hU hV,max B D,max C K,hc.trans (le_max_left _ _),?_,?_⟩
  · exact fun n x hx => max_le_max (b n x hx.1) (e n x hx.2)
  · intro n x hx y hy
    have pos := Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) α
    exact max_le ((d n x hx.1 y hy.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) pos))
      ((t n x hx.2 y hy.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) pos))

theorem add {v : ℕ → X → F} (hf : UniformHolderNear α f p)
    (hv : UniformHolderNear α v p) : UniformHolderNear α (fun n x => f n x + v n x) p := by
  obtain ⟨U,hU,B,C,hc,b,d⟩ := hf
  obtain ⟨V,hV,D,K,hk,e,t⟩ := hv
  refine ⟨U ∩ V,inter_mem hU hV,B+D,C+K,add_nonneg hc hk,?_,?_⟩
  · exact fun n x hx => (norm_add_le _ _).trans (add_le_add (b n x hx.1) (e n x hx.2))
  · intro n x hx y hy
    rw [add_mul]
    exact (dist_add_add_le _ _ _ _).trans (add_le_add (d n x hx.1 y hy.1) (t n x hx.2 y hy.2))

theorem zero : UniformHolderNear α (fun _ : ℕ => fun _ : X => (0:F)) p :=
  ⟨univ,univ_mem,0,0,le_rfl,by simp,by simp⟩

theorem sum {ι : Type*} (s : Finset ι) {v : ι → ℕ → X → F}
    (h : ∀ i ∈ s, UniformHolderNear α (v i) p) :
    UniformHolderNear α (fun n x => ∑ i ∈ s, v i n x) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (α:=α) (p:=p) (F:=F))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem precomp [NormedSpace ℝ F] [NormedSpace ℝ G] {q : G} {φ : G → F}
    {v : ℕ → F → H} (hv : UniformHolderNear α v (φ q)) (ha : 0 ≤ α)
    (hφ : ContDiffAt ℝ 1 φ q) : UniformHolderNear α (fun n x => v n (φ x)) q := by
  obtain ⟨U,hU,B,C,hc,b,d⟩ := hv
  obtain ⟨k,S,hS,t⟩ := hφ.exists_lipschitzOnWith
  refine ⟨S ∩ φ ⁻¹' U,inter_mem hS (hφ.continuousAt.preimage_mem_nhds hU),B,C*(k:ℝ)^α,
    by positivity,fun n x hx => b n _ hx.2,?_⟩
  intro n x hx y hy
  have e := Real.rpow_le_rpow dist_nonneg (t.dist_le_mul x hx.1 y hy.1) ha
  rw [Real.mul_rpow k.coe_nonneg dist_nonneg] at e
  rw [mul_assoc]
  exact (d n _ hx.2 _ hy.2).trans (mul_le_mul_of_nonneg_left e hc)

theorem postcomp [NormedSpace ℝ F] [NormedSpace ℝ G] [ProperSpace F]
    (hf : UniformHolderNear α f p) {φ : F → G} (hφ : ContDiff ℝ 1 φ) :
    UniformHolderNear α (fun n x => φ (f n x)) p := by
  obtain ⟨U,hU,B,C,hc,b,d⟩ := hf
  have hK := isCompact_closedBall (0:F) B
  obtain ⟨k,lip⟩ := hφ.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall _ _) hK
  obtain ⟨R,bound⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have mem n x hx := mem_closedBall_zero_iff.mpr (b n x hx)
  refine ⟨U,hU,R,(k:ℝ)*C,mul_nonneg k.coe_nonneg hc,fun n x hx => bound _ (mem n x hx),?_⟩
  intro n x hx y hy
  rw [mul_assoc]
  exact (lip.dist_le_mul _ (mem n x hx) _ (mem n y hy)).trans
    (mul_le_mul_of_nonneg_left (d n x hx y hy) k.coe_nonneg)

theorem of_c1 [NormedSpace ℝ F] [NormedSpace ℝ G] {φ : F → G} {x : F}
    (ha : 0 ≤ α) (hb : α ≤ 1) (hφ : ContDiffAt ℝ 1 φ x) :
    UniformHolderNear α (fun _ => φ) x := by
  obtain ⟨U,hU,C,hc,d⟩ := Ricci5.Analysis.holderNear_of_c1 hφ ha hb
  have b := hφ.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖φ x‖))
  exact ⟨U ∩ {z | ‖φ z‖ < ‖φ x‖+1},inter_mem hU b,_,C,hc,fun _ _ hz => hz.2.le,
    fun _ z hz t ht => d z hz.1 t ht.1⟩

end UniformHolderNear
end

variable {u : OneForm} {α : ℝ}

/-- Uniform Hölder bounds for one-form components are preserved by
a change of chart, with a neighbourhood and constant independent of n. -/
theorem holder_change {w : ℕ → OneForm} {y : Resolved} (F G : SurfaceFrame y)
    (ha : 0 ≤ α) (hb : α ≤ 1)
    (hg : UniformHolderNear α (fun n => representative (w n) G.index) G.parameter.val) :
    UniformHolderNear α (fun n => representative (w n) F.index) F.parameter.val := by
  rcases F with ⟨i,p,rfl⟩
  rcases G with ⟨j,q,hq⟩
  let _ : Nonempty i.domain := ⟨p⟩
  let _ : Nonempty j.domain := ⟨q⟩
  let H := j.chart ∘ i.chart.symm
  have hx : p.val ∈ i.chart.target := i.chart_target.symm ▸ p.property
  have hs : i.chart.symm p.val ∈ j.chart.source := by
    rw [i.chart_symm_param p,←hq]
    exact j.param_mem_source q
  have hp : H p.val = q.val := by simp only [H,comp_apply,i.chart_symm_param,←hq,j.chart_param]
  have dh := atlas_change_analytic i.mem_atlas j.mem_atlas hx hs
  change UniformHolderNear α (fun n => representative (w n) j) q.val at hg
  rw [←hp] at hg
  have hH : ContDiffAt ℝ 1 H p.val := (dh.restrict_scalars ℝ).of_le (by simp)
  have b := hg.precomp ha hH
  let ev (a : C2) (n : ℕ) (z : C2) := covPair (representative (w n) j (H z)) (fderiv ℂ H z a)
  have sm (a : C2) : UniformHolderNear α (ev a) p.val := by
    have t : ContDiffAt ℝ 1 (fun z => fderiv ℂ H z a) p.val :=
      (((dh.fderiv_right (m:=⊤) (by simp)).clm_apply (contDiffAt_const (c:=a))).restrict_scalars ℝ).of_le
        (by simp)
    exact (b.prod (UniformHolderNear.of_c1 ha hb t)).postcomp
      (φ:=fun p : C2 × C2 => covPair p.1 p.2) (by unfold covPair; fun_prop)
  apply ((sm (1,0)).prod (sm (0,1))).congr
  filter_upwards [i.domain_open.mem_nhds p.property,(i.chart.symm.continuousAt hx).preimage_mem_nhds
    (j.chart.open_source.mem_nhds hs)] with z hz hn n
  let a : i.domain := ⟨z,hz⟩
  change i.chart.symm z ∈ j.chart.source at hn
  rw [i.chart_symm_param a] at hn
  obtain ⟨d,e⟩ := j.source_rep hn
  let F := i.atParam a
  let G : SurfaceFrame (i.param a) := ⟨j,d,e⟩
  have he : H z = d.val := by rw [show H z=j.chart (i.chart.symm a.val) from rfl,
    i.chart_symm_param a,←e,j.chart_param]
  have identity (v : C2) : ev v n z = covPair (representative (w n) i z) v := by
    have E := chart_change F G (w n _) v
    rw [←representative_frame (w n) G,←representative_frame (w n) F] at E
    change covPair (representative (w n) j (H z)) (fderiv ℂ H z v)=_
    rw [he]
    exact E
  change representative (w n) i z = (ev (1,0) n z,ev (0,1) n z)
  rw [identity,identity]
  simp [covPair]

private theorem representative_sum {ι : Type*} (s : Finset ι) (w : ι → OneForm)
    (i : ChartIndex) (p : i.domain) :
    representative (∑ j ∈ s, w j) i p.val = ∑ j ∈ s, representative (w j) i p.val := by
  simp only [representative_at,chartCoeffs,FibreWeight.coefficients,
    ContinuousLinearMap.comp_apply,Finset.sum_apply,sum_apply]
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha,← ih]
    rfl

namespace Smoothing
variable (D : Smoothing u α)

theorem holder_piece (ha : 0 ≤ α) (hb : α ≤ 1) (k : D.s) (i : ChartIndex)
    (z : C2) (hz : z ∈ i.domain) :
    UniformHolderNear α (fun n => representative (piece (D.frame k) (D.ρ k) (D.V k n)) i) z := by
  let F := D.frame k
  let a := D.ρ k
  let _ : Nonempty F.index.domain := ⟨F.parameter⟩
  let p : i.domain := ⟨z,hz⟩
  let _ : Nonempty i.domain := ⟨p⟩
  by_cases hs : i.param p ∈ tsupport a
  · obtain ⟨q,hq⟩ := F.index.source_rep (D.support k hs).1
    let G : SurfaceFrame (i.param p) := ⟨F.index,q,hq⟩
    apply holder_change (i.atParam p) G ha hb
    change UniformHolderNear α (fun n => representative (piece F a (D.V k n)) F.index) q.val
    have ht : q.val ∈ F.chart.target := by
      change q.val ∈ F.index.chart.target
      rw [F.index.chart_target]
      exact q.property
    have c : ContMDiffAt complexCoordinatesModel realModel (⊤ : ℕ∞) F.chart.symm q.val :=
      (realChart_symm_smooth F).contMDiffAt (F.chart.open_target.mem_nhds ht)
    have d := (a.contMDiff.contMDiffAt.comp q.val c).contDiffAt.of_le (m:=1) (by simp)
    have inside : q.val ∈ ball F.parameter.val (D.r k) := by
      have hit : F.chart (i.param p) ∈ ball F.parameter.val (D.r k) := (D.support k hs).2
      rw [← hq] at hit
      rwa [← F.index.chart_param q]
    have b : UniformHolderNear α (D.V k) q.val := by
      refine ⟨ball F.parameter.val (D.r k),isOpen_ball.mem_nhds inside,D.B k,D.C k,D.nonneg k,
        fun n x hx => D.bound k n x (ball_subset_closedBall hx),?_⟩
      intro n x hx y hy
      rw [dist_eq_norm]
      exact D.holder k n x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
    have sm : ContDiff ℝ 1 (fun p : ℝ × C2 => p.1 • p.2) := contDiff_fst.smul contDiff_snd
    apply (((UniformHolderNear.of_c1 ha hb d).prod b).postcomp sm).congr
    filter_upwards [F.index.domain_open.mem_nhds q.property] with t h n
    let r : F.index.domain := ⟨t,h⟩
    change representative (piece F a (D.V k n)) F.index r.val =
      a (F.index.chart.symm r.val) • D.V k n r.val
    rw [F.index.chart_symm_param,piece_chart]
  · have ht : z ∈ i.chart.target := by rw [i.chart_target]; exact hz
    have e := notMem_tsupport_iff_eventuallyEq.mp hs
    rw [← i.chart_symm_param p] at e
    apply UniformHolderNear.zero.congr
    filter_upwards [i.domain_open.mem_nhds hz,(i.chart.symm.continuousAt ht).eventually e]
      with t h ht' n
    let r : i.domain := ⟨t,h⟩
    change a (i.chart.symm r.val) = 0 at ht'
    rw [i.chart_symm_param] at ht'
    rw [representative_at _ i r,piece_zero _ _ _ ht']
    rfl

theorem holder_chart (ha : 0 ≤ α) (hb : α ≤ 1) (i : ChartIndex)
    (p : C2) (hp : p ∈ i.domain) :
    UniformHolderNear α (fun n => representative (D.form n) i) p := by
  have h := UniformHolderNear.sum Finset.univ (fun k _ => D.holder_piece ha hb k i p hp)
  apply h.congr
  filter_upwards [i.domain_open.mem_nhds hp] with z hz n
  exact representative_sum _ _ i ⟨z,hz⟩

end Smoothing

end Ricci5.Kummer.RealGeometry.Localize

