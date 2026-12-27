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
local instance instModeLiftTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Submodule ℝ E}
    {C : ℝ} {A : E →L[ℝ] F}

/-- Transfer a limit through a varying family of operators, using a lower
bound only on the subspace of admissible variations. -/
theorem mode_limit_lift {ι : Type} {l : Filter ι} [l.NeBot] {X : ι → E}
    {B : ι → E →L[ℝ] F} {v : F}
    (cp : 0 < C) (cl : IsClosed (K : Set E))
    (low : ∀ z ∈ K, ‖z‖ ≤ C * ‖A z‖)
    (b : Tendsto B l (𝓝 A)) (h : Tendsto (fun i => B i (X i)) l (𝓝 v))
    (m : ∀ᶠ i in l, X i ∈ K ∧ ‖X i‖ ≤ C * ‖B i (X i)‖) :
    ∃ x ∈ K, Tendsto X l (𝓝 x) ∧ A x = v := by
  have small : Tendsto (fun i => (A-B i) (X i)) l (𝓝 0) := by
    have t := (tendsto_const_nhds (x:=A)).sub b
    have g := t.norm.mul ((tendsto_const_nhds (x:=C)).mul h.norm)
    rw [sub_self,norm_zero,zero_mul] at g
    apply squeeze_zero_norm' _ g
    filter_upwards [m] with i hi
    exact ((A-B i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hi.2 (norm_nonneg _))
  have t : Tendsto (fun i => A (X i)) l (𝓝 v) := by
    simpa only [_root_.sub_apply,sub_add_cancel,zero_add] using small.add h
  have ca : Cauchy (Filter.map X l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε ep
    have e : 0 < ε/C/2 := by positivity
    let U := {i | X i ∈ K ∧ dist (A (X i)) v < ε/C/2}
    have mem : U ∈ l := inter_mem (m.mono fun _ hi => hi.1) (t (ball_mem_nhds _ e))
    refine ⟨X '' U,image_mem_map mem,?_⟩
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    rw [dist_eq_norm]
    apply (low _ (K.sub_mem hi.1 hj.1)).trans_lt
    rw [map_sub,←dist_eq_norm,mul_comm,←lt_div_iff₀ cp]
    exact (dist_triangle_right _ _ v).trans_lt (by linarith only [hi.2,hj.2])
  obtain ⟨x,hx⟩ := CompleteSpace.complete ca
  have tx : Tendsto X l (𝓝 x) := hx
  exact ⟨x,cl.mem_of_tendsto tx (m.mono fun _ hi => hi.1),tx,
    tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp tx) t⟩



theorem mode_moving_slope {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Labels → Y} {x : Labels} (h : ContDiffAt ℝ 1 f x) (p : Labels) :
    Tendsto (fun z : Labels × ℝ => z.2⁻¹ • (f (z.1+z.2 • p)-f z.1))
      (𝓝 x ×ˢ stepFilter) (𝓝 (fderiv ℝ f x p)) := by
  let L := ContinuousLinearMap.fst ℝ Labels C2
  have d : ContDiffAt ℝ 1 (f ∘ L) (x,0) := h.comp _ L.contDiff.contDiffAt
  have m : Tendsto (fun z : Labels × ℝ => (z.1,(0:C2)))
      (𝓝 x ×ˢ stepFilter) (𝓝 (x,0)) := tendsto_fst.prodMk_nhds tendsto_const_nhds
  have a := moving_quotient d m tendsto_snd p
  rw [((h.differentiableAt one_ne_zero).hasFDerivAt.comp (x,0) L.hasFDerivAt).fderiv] at a
  exact a

variable {S : Set Labels} {B : Labels → E →L[ℝ] F}
    {X : Labels → E} {g : Labels → F}

structure ModeLower (B : Labels → E →L[ℝ] F) (K : Submodule ℝ E) (S : Set Labels)
    (C : ℝ) : Prop where
  op : IsOpen S
  cp : 0 < C
  cl : IsClosed (K : Set E)
  low : ∀ u ∈ S, ∀ z ∈ K, ‖z‖ ≤ C * ‖B u z‖
  reg : ContDiffOn ℝ ∞ B S

theorem ModeLower.continuous (h : ModeLower B K S C)
    (mem : ∀ u ∈ S, X u ∈ K) (eq : ∀ u ∈ S, B u (X u) = g u)
    (cg : ContinuousOn g S) : ContinuousOn X S := by
  intro u hu
  have b := (h.reg.continuousOn.continuousAt (h.op.mem_nhds hu)).tendsto
  have a : Tendsto (fun v => B v (X v)) (𝓝 u) (𝓝 (g u)) := by
    apply (cg.continuousAt (h.op.mem_nhds hu)).tendsto.congr'
    filter_upwards [h.op.mem_nhds hu] with v hv using (eq v hv).symm
  obtain ⟨x,hx,t,e⟩ := mode_limit_lift h.cp h.cl (h.low u hu) b a (by
    filter_upwards [h.op.mem_nhds hu] with v hv using ⟨mem v hv,h.low v hv _ (mem v hv)⟩)
  have r : X u = x := by
    have d := h.low u hu _ (K.sub_mem (mem u hu) hx)
    rw [map_sub,eq u hu,e,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at d
    exact d
  exact ContinuousAt.continuousWithinAt (show Tendsto X (𝓝 u) (𝓝 (X u)) from r.symm ▸ t)

theorem ModeLower.lines (h : ModeLower B K S C)
    (mem : ∀ u ∈ S, X u ∈ K) (eq : ∀ u ∈ S, B u (X u) = g u)
    (cg : ContDiffOn ℝ 1 g S) {u : Labels} (hu : u ∈ S) (p : Labels) :
    Tendsto (fun z : Labels × ℝ => z.2⁻¹ • (X (z.1+z.2 • p)-X z.1))
      (𝓝 u ×ˢ stepFilter) (𝓝 (lineDeriv ℝ X u p)) ∧
      lineDeriv ℝ X u p ∈ K ∧
      B u (lineDeriv ℝ X u p) = fderiv ℝ g u p - fderiv ℝ B u p (X u) := by
  let l := 𝓝 u ×ˢ stepFilter
  let w := fun z : Labels × ℝ => z.1+z.2 • p
  let D := fun z : Labels × ℝ => z.2⁻¹ • (X (w z)-X z.1)
  have a : Tendsto Prod.fst l (𝓝 u) := tendsto_fst
  have b : Tendsto Prod.snd l (𝓝[≠] (0:ℝ)) := tendsto_snd
  have t : Tendsto w l (𝓝 u) := by
    simpa using a.add ((b.mono_right nhdsWithin_le_nhds).smul_const p)
  have m := h.op.mem_nhds hu
  have reg := (h.reg.contDiffAt m).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  have cx := ((h.continuous mem eq cg.continuousOn).continuousAt m).tendsto.comp a
  have r : Tendsto (fun z => B (w z) (D z)) l
      (𝓝 (fderiv ℝ g u p - fderiv ℝ B u p (X u))) := by
    apply ((mode_moving_slope (cg.contDiffAt m) p).sub
      (((continuous_fst.clm_apply continuous_snd).tendsto (fderiv ℝ B u p,X u)).comp ((mode_moving_slope reg p).prodMk_nhds cx))).congr'
    filter_upwards [a m,t m] with z hz hw
    change z.2⁻¹ • (g (w z) - g z.1) - (z.2⁻¹ • (B (w z) - B z.1)) (X z.1) = _
    rw [←eq _ hw,←eq _ hz,_root_.smul_apply,_root_.sub_apply]
    unfold D
    rw [map_smul,map_sub,←smul_sub]
    congr 1
    abel
  obtain ⟨x,hx,tx,e⟩ := mode_limit_lift h.cp h.cl (h.low u hu)
    (reg.continuousAt.tendsto.comp t) r (by
      filter_upwards [a m,t m] with z hz hw
      have md := K.smul_mem z.2⁻¹ (K.sub_mem (mem _ hw) (mem _ hz))
      exact ⟨md,h.low _ hw _ md⟩)
  have hd : HasLineDerivAt ℝ X x u p := hasLineDerivAt_iff_tendsto_slope_zero.mpr
    (tx.comp (tendsto_const_nhds.prodMk tendsto_id))
  rw [hd.lineDeriv]
  exact ⟨tx,hx,e⟩


/-- A coercive equation on a fixed closed subspace inherits every finite
parameter order. No surjectivity or complement of its range is required. -/
theorem ModeLower.orders (h : ModeLower B K S C) (n : ℕ)
    (mem : ∀ u ∈ S, X u ∈ K) (eq : ∀ u ∈ S, B u (X u) = g u)
    (cg : ContDiffOn ℝ n g S) : ContDiffOn ℝ n X S := by
  induction n generalizing X g with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact h.continuous mem eq cg.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ] at cg ⊢
    have cx := ih mem eq (cg.of_le (by exact_mod_cast Nat.le_succ n))
    have l {u} (hu : u ∈ S) := h.lines mem eq (cg.of_le (by simp)) hu
    have dl (p : Labels) : ContDiffOn ℝ n (fun u => lineDeriv ℝ X u p) S := by
      have dg := cg.fderiv_of_isOpen h.op le_rfl
      have db := h.reg.fderiv_of_isOpen h.op (show (n:WithTop ℕ∞)+1 ≤ ∞ by simp)
      exact ih (fun _ hu => (l hu p).2.1) (fun _ hu => (l hu p).2.2)
        ((dg.clm_apply contDiffOn_const).sub ((db.clm_apply contDiffOn_const).clm_apply cx))
    have df (u) (hu : u ∈ S) : DifferentiableAt ℝ X u := by
      apply line_differentiable _ (fun p => (dl p).continuousOn.continuousAt (h.op.mem_nhds hu))
      filter_upwards [h.op.mem_nhds hu] with y hy using fun p => (l hy p).1
    rw [contDiffOn_succ_iff_fderiv_of_isOpen h.op]
    refine ⟨fun u hu => (df u hu).differentiableWithinAt,by simp,contDiffOn_clm_apply.mpr ?_⟩
    intro p
    exact (dl p).congr fun u hu => (df u hu).lineDeriv_eq_fderiv.symm

theorem ModeLower.smooth (h : ModeLower B K S C)
    (mem : ∀ u ∈ S, X u ∈ K) (eq : ∀ u ∈ S, B u (X u) = g u)
    (cg : ContDiffOn ℝ ∞ g S) : ContDiffOn ℝ ∞ X S :=
  contDiffOn_infty.mpr fun n => h.orders n mem eq (contDiffOn_infty.mp cg n)


/-- The reference vector need not lie in the space of variations. It
suffices to control a generating subspace, before taking its closure. -/
theorem mode_affine_lift (op : IsOpen S) (cp : 0 < C)
    (reg : ContDiffOn ℝ ∞ B S) (cg : ContDiffOn ℝ ∞ g S)
    (eq : ∀ u ∈ S, B u (X u) = g u) (x : E)
    (mem : ∀ u ∈ S, X u - x ∈ K)
    (low : ∀ u ∈ S, ∀ z ∈ K, ‖z‖ ≤ C * ‖B u z‖) :
    ContDiffOn ℝ ∞ X S := by
  have h : ModeLower B K.topologicalClosure S C := by
    refine ⟨op,cp,K.isClosed_topologicalClosure,?_ ,reg⟩
    intro u hu z hz
    exact closure_minimal (s:=(K:Set E))
      (t:={v | ‖v‖ ≤ C * ‖B u v‖}) (fun _ hv => low u hu _ hv)
      (isClosed_le continuous_norm (continuous_const.mul (B u).continuous.norm)) hz
  have d := h.smooth (X:=fun u => X u-x) (fun _ hu => K.le_topologicalClosure (mem _ hu))
    (g:=fun u => g u - B u x) (fun u hu => by rw [map_sub,eq u hu])
    (cg.sub (reg.clm_apply contDiffOn_const))
  simpa using d.add (contDiffOn_const (c:=x))

end Ricci5.Kummer.Forms.IndependentMarking
